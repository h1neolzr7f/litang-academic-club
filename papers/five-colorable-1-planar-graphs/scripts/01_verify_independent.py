#!/usr/bin/env python3
"""Stage 1: Independent Dual Verification for mo-474314 (1-Planar Min-Degree-7 Graph with chi=6).

Independently parses lean/mo-474314.lean and verifies using Python stdlib only
(exact integer and Fraction arithmetic, zero floating point, zero Lean code sharing):
  1. Static Lean hygiene audit (lines, bytes, SHA-256, declarations, zero forbidden tokens).
  2. Graph invariants: 48 vertices, 177 edges, symmetry/looplessness, degree sequence
     (minDegree = 7, maxDegree = 10), decomposition into two 7-regular 24-vertex
     augmented rhombicuboctahedra joined by 9 bridge edges, exact vertex connectivity kappa(G).
  3. Exact straight-line 1-planarity in R^2 via exact rational open-segment intersection
     over all C(177,2) = 15,576 edge pairs and all 48*177 = 8,496 vertex-edge pairs.
  4. Exact chromatic number chi(G) = 6: K_6 clique certificate (forbidding 5-coloring)
     plus an independently constructed & checked explicit proper 6-coloring of all 48 vertices.
"""
from collections import deque
from fractions import Fraction
import hashlib
import json
import os
import re
import sys
import time


def parse_match_int(src: str, def_name: str) -> dict[int, int]:
    m = re.search(rf"private def {def_name}\b.*?:=\s*(?:fin\d+\s*<\|\s*)?match\b(.*?)\|\s*_\s*=>", src, re.S)
    assert m, f"Could not parse {def_name}"
    out = {}
    for k, v in re.findall(r"\|\s*(\d+)\s*=>\s*(-?\d+)", m.group(1)):
        out[int(k)] = int(v)
    return out


def parse_edge_idx(src: str) -> dict[tuple[int, int], int]:
    m = re.search(r"private def edgeIdx\b.*?match\b(.*?)\|\s*_,\s*_\s*=>", src, re.S)
    assert m, "Could not parse edgeIdx"
    out = {}
    for u, v, idx in re.findall(r"\|\s*(\d+)\s*,\s*(\d+)\s*=>\s*(\d+)", m.group(1)):
        out[(int(u), int(v))] = int(idx)
    return out


def parse_partner(src: str) -> dict[int, int]:
    m = re.search(r"private def partner\b.*?match\b(.*?)\|\s*_\s*=>\s*none", src, re.S)
    assert m, "Could not parse partner"
    out = {}
    for e1, e2 in re.findall(r"\|\s*(\d+)\s*=>\s*some\s*\(fin177\s+(\d+)\)", m.group(1)):
        out[int(e1)] = int(e2)
    return out


def static_hygiene(lean_path: str) -> dict:
    raw = open(lean_path, "rb").read()
    src = raw.decode("utf-8")
    lines = src.splitlines()
    # Strip line comments and block comments for token check
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    no_comments = "\n".join(re.sub(r"--.*", "", ln) for ln in no_block.splitlines())

    forbidden_patterns = {
        "sorry": r"\bsorry\b",
        "admit": r"\badmit\b",
        "axiom": r"^\s*(?:private\s+)?axiom\b",
        "native_decide": r"\bnative_decide\b",
        "unsafe": r"\bunsafe\b",
        "implemented_by": r"\bimplemented_by\b",
        "extern": r"@\[extern\b",
        "partial": r"^\s*(?:private\s+)?partial\b",
    }
    forbidden_hits = {
        k: len(re.findall(pat, no_comments, flags=re.M))
        for k, pat in forbidden_patterns.items()
    }
    thm_lemma_count = len(re.findall(r"^\s*(?:private\s+)?(?:theorem|lemma)\s+", no_comments, flags=re.M))
    def_count = len(re.findall(r"^\s*(?:private\s+)?def\s+", no_comments, flags=re.M))
    inst_count = len(re.findall(r"^\s*(?:private\s+)?instance\b", no_comments, flags=re.M))
    return {
        "sha256": hashlib.sha256(raw).hexdigest(),
        "lines": len(lines),
        "bytes": len(raw),
        "theorem_and_lemma_count": thm_lemma_count,
        "definition_count": def_count,
        "instance_count": inst_count,
        "forbidden_token_hits": forbidden_hits,
        "clean": all(v == 0 for v in forbidden_hits.values()),
    }


def exact_vertex_connectivity(n: int, adj: list[set[int]]) -> tuple[int, list[int]]:
    """Compute exact vertex connectivity kappa(G) via Edmonds-Karp on the vertex-splitting network."""
    def max_flow(src_v: int, dst_v: int) -> tuple[int, list[int]]:
        # Nodes: v_in = 2*v, v_out = 2*v+1. Source = 2*src_v+1, Sink = 2*dst_v.
        N = 2 * n
        cap = [dict() for _ in range(N)]

        def add_edge(a: int, b: int, c: int):
            cap[a][b] = cap[a].get(b, 0) + c
            cap[b].setdefault(a, 0)

        INF = n + 5
        for v in range(n):
            add_edge(2 * v, 2 * v + 1, 1)
        for u in range(n):
            for v in adj[u]:
                add_edge(2 * u + 1, 2 * v, INF)

        s, t = 2 * src_v + 1, 2 * dst_v
        flow = 0
        while True:
            parent = [-1] * N
            parent[s] = s
            q = deque([s])
            while q and parent[t] == -1:
                u = q.popleft()
                for v, c in cap[u].items():
                    if c > 0 and parent[v] == -1:
                        parent[v] = u
                        q.append(v)
            if parent[t] == -1:
                break
            cur = t
            while cur != s:
                p = parent[cur]
                cap[p][cur] -= 1
                cap[cur][p] += 1
                cur = p
            flow += 1

        # Extract minimum vertex cut from residual reachability
        vis = [False] * N
        vis[s] = True
        q = deque([s])
        while q:
            u = q.popleft()
            for v, c in cap[u].items():
                if c > 0 and not vis[v]:
                    vis[v] = True
                    q.append(v)
        cut = [v for v in range(n) if v != src_v and v != dst_v and vis[2 * v] and not vis[2 * v + 1]]
        return flow, cut

    best_k = n - 1
    best_cut = []
    for u in range(n):
        for v in range(u + 1, n):
            if v in adj[u]:
                continue
            f, cut = max_flow(u, v)
            if f < best_k:
                best_k = f
                best_cut = cut
    return best_k, best_cut


def open_seg_intersection(p1, p2, p3, p4):
    """Exact rational intersection of open segments (p1,p2) and (p3,p4).

    Returns (intersects_bool, det, point_or_None).
    """
    x1, y1 = p1
    x2, y2 = p2
    x3, y3 = p3
    x4, y4 = p4
    dx1, dy1 = x2 - x1, y2 - y1
    dx2, dy2 = x4 - x3, y4 - y3
    det = dx1 * dy2 - dy1 * dx2
    if det != 0:
        # p1 + s*(p2-p1) = p3 + t*(p4-p3)
        # s*dx1 - t*dx2 = x3 - x1
        # s*dy1 - t*dy2 = y3 - y1
        rx, ry = x3 - x1, y3 - y1
        # Cramer's rule with determinant -det:
        # s = (-rx*dy2 + ry*dx2) / (-det) = (rx*dy2 - ry*dx2) / det
        # t = (dx1*ry - dy1*rx) / (-det) = (dy1*rx - dx1*ry) / det  -- wait, let's check sign!
        # Let's solve directly:
        # (s)*dx1 + (-t)*dx2 = rx
        # (s)*dy1 + (-t)*dy2 = ry
        # Matrix M = [[dx1, -dx2], [dy1, -dy2]], det(M) = -det.
        # M * [s, t]^T = [rx, ry]^T =>
        # s = det([[rx, -dx2], [ry, -dy2]]) / (-det) = (rx*dy2 - ry*dx2) / det
        # t = det([[dx1, rx], [dy1, ry]]) / (-det) = (dy1*rx - dx1*ry) / det
        s = Fraction(rx * dy2 - ry * dx2, det)
        t = Fraction(dy1 * rx - dx1 * ry, det)
        if 0 < s < 1 and 0 < t < 1:
            px = Fraction(x1) + s * dx1
            py = Fraction(y1) + s * dy1
            assert px == Fraction(x3) + t * dx2 and py == Fraction(y3) + t * dy2
            return True, det, (s, t, px, py)
        return False, det, None
    else:
        # Collinear check: cross(p1, p2, p3)
        c = dx1 * (y3 - y1) - dy1 * (x3 - x1)
        if c != 0:
            return False, 0, None
        # Collinear: project onto axis with nonzero span
        if dx1 != 0:
            a1, b1 = sorted([x1, x2])
            a2, b2 = sorted([x3, x4])
        else:
            a1, b1 = sorted([y1, y2])
            a2, b2 = sorted([y3, y4])
        if max(a1, a2) < min(b1, b2):
            return True, 0, "COLLINEAR_OVERLAP"
        return False, 0, None


def point_in_open_segment(p, a, b) -> bool:
    px, py = p
    ax, ay = a
    bx, by = b
    if (bx - ax) * (py - ay) - (by - ay) * (px - ax) != 0:
        return False
    if ax != bx:
        lo, hi = (ax, bx) if ax < bx else (bx, ax)
        return lo < px < hi
    lo, hi = (ay, by) if ay < by else (by, ay)
    return lo < py < hi


def find_k_coloring(n: int, adj: list[set[int]], k: int):
    """Exact DSATUR backtracking solver for k-coloring."""
    colors = [-1] * n

    def backtrack(colored_count: int) -> bool:
        if colored_count == n:
            return True
        # Pick uncolored vertex with maximum saturation (ties by degree)
        best_v = -1
        best_sat = -1
        best_deg = -1
        best_used = None
        for v in range(n):
            if colors[v] != -1:
                continue
            used = {colors[u] for u in adj[v] if colors[u] != -1}
            sat = len(used)
            deg = len(adj[v])
            if sat > best_sat or (sat == best_sat and deg > best_deg):
                best_v, best_sat, best_deg, best_used = v, sat, deg, used
        for c in range(k):
            if c not in best_used:
                colors[best_v] = c
                if backtrack(colored_count + 1):
                    return True
                colors[best_v] = -1
        return False

    if backtrack(0):
        return colors
    return None


def main():
    t0 = time.perf_counter()
    lean_path = sys.argv[1] if len(sys.argv) > 1 else "lean/mo-474314.lean"
    out_json = sys.argv[2] if len(sys.argv) > 2 else "reports/verification_report.json"

    hygiene = static_hygiene(lean_path)
    assert hygiene["clean"], f"Forbidden Lean tokens detected: {hygiene['forbidden_token_hits']}"

    src = open(lean_path, encoding="utf-8").read()
    adj_mask = parse_match_int(src, "adjMask")
    px = parse_match_int(src, "px")
    py = parse_match_int(src, "py")
    edge_u = parse_match_int(src, "edgeU")
    edge_v = parse_match_int(src, "edgeV")
    edge_idx_map = parse_edge_idx(src)
    partner_map = parse_partner(src)

    n = 48
    m = 177
    assert len(adj_mask) == n and len(px) == n and len(py) == n
    assert len(edge_u) == m and len(edge_v) == m and len(edge_idx_map) == m

    # 1. Graph verification
    adj = [set() for _ in range(n)]
    for u in range(n):
        assert ((adj_mask[u] >> u) & 1) == 0, f"Self-loop at {u}"
        for v in range(n):
            bit_uv = (adj_mask[u] >> v) & 1
            bit_vu = (adj_mask[v] >> u) & 1
            assert bit_uv == bit_vu, f"Asymmetric adjacency ({u},{v})"
            if bit_uv:
                adj[u].add(v)

    edges_from_mask = sorted((u, v) for u in range(n) for v in adj[u] if u < v)
    edges_from_table = [(edge_u[i], edge_v[i]) for i in range(m)]
    assert edges_from_mask == edges_from_table, "adjMask and edgeU/edgeV mismatch!"
    for i, (u, v) in enumerate(edges_from_table):
        assert edge_idx_map[(u, v)] == i, f"edgeIdx mismatch at ({u},{v})"

    degrees = [len(adj[v]) for v in range(n)]
    deg_hist = {}
    for d in degrees:
        deg_hist[str(d)] = deg_hist.get(str(d), 0) + 1
    assert min(degrees) == 7, f"Expected minDegree 7, got {min(degrees)}"

    # Structural decomposition: R2+ = {0,1,2} U {6..26}, R1+ = {3,4,5} U {27..47}
    v_r2 = [0, 1, 2] + list(range(6, 27))
    v_r1 = [3, 4, 5] + list(range(27, 48))
    set_r2, set_r1 = set(v_r2), set(v_r1)
    assert len(set_r2) == 24 and len(set_r1) == 24 and set_r2.isdisjoint(set_r1)
    e_r2 = [(u, v) for (u, v) in edges_from_table if u in set_r2 and v in set_r2]
    e_r1 = [(u, v) for (u, v) in edges_from_table if u in set_r1 and v in set_r1]
    e_bridge = [(u, v) for (u, v) in edges_from_table if (u in set_r2) != (v in set_r2)]
    assert len(e_r2) == 84 and len(e_r1) == 84 and len(e_bridge) == 9
    # Check both R2+ and R1+ are 7-regular
    deg_r2 = [len(adj[v] & set_r2) for v in v_r2]
    deg_r1 = [len(adj[v] & set_r1) for v in v_r1]
    assert all(d == 7 for d in deg_r2) and all(d == 7 for d in deg_r1)

    # Check exact vertex connectivity of G and of R2+ (the 24-vertex augmented rhombicuboctahedron)
    kappa_G, min_cut_G = exact_vertex_connectivity(n, adj)
    r2_idx = {v: i for i, v in enumerate(v_r2)}
    adj_r2 = [{r2_idx[w] for w in adj[v] if w in set_r2} for v in v_r2]
    kappa_R, min_cut_R = exact_vertex_connectivity(24, adj_r2)

    # 2. Geometric 1-planarity verification (exact rational arithmetic)
    t_geom0 = time.perf_counter()
    pts = [(px[v], py[v]) for v in range(n)]
    assert len(set(pts)) == n, "Duplicate vertex coordinates!"

    vert_on_edge_hits = 0
    for u, v in edges_from_table:
        for w in range(n):
            if w != u and w != v and point_in_open_segment(pts[w], pts[u], pts[v]):
                vert_on_edge_hits += 1
    assert vert_on_edge_hits == 0, f"Found {vert_on_edge_hits} vertex-on-open-edge incidences!"

    exact_crossings = []
    cross_count_per_edge = [0] * m
    total_edge_pairs = 0
    for i in range(m):
        u1, v1 = edges_from_table[i]
        for j in range(i + 1, m):
            total_edge_pairs += 1
            u2, v2 = edges_from_table[j]
            hit, det, info = open_seg_intersection(pts[u1], pts[v1], pts[u2], pts[v2])
            if hit:
                assert info != "COLLINEAR_OVERLAP" and det != 0, f"Degenerate overlap ({i},{j})"
                exact_crossings.append((i, j))
                cross_count_per_edge[i] += 1
                cross_count_per_edge[j] += 1

    assert max(cross_count_per_edge) == 1, f"Not 1-planar! Max crossings per edge = {max(cross_count_per_edge)}"
    # Verify exact match with Lean's partner involution
    partner_pairs = sorted((min(k, v), max(k, v)) for k, v in partner_map.items() if k < v)
    for k, v in partner_map.items():
        assert partner_map.get(v) == k, f"Partner not involutive at {k}"
    assert exact_crossings == partner_pairs, "Exact rational crossings differ from Lean partner table!"

    # Classify crossings by region (R2+, R1+, bridge)
    cross_r2 = sum(1 for i, j in exact_crossings if edges_from_table[i][0] in set_r2 and edges_from_table[i][1] in set_r2)
    cross_r1 = sum(1 for i, j in exact_crossings if edges_from_table[i][0] in set_r1 and edges_from_table[i][1] in set_r1)
    cross_bridge = len(exact_crossings) - cross_r2 - cross_r1
    assert (cross_r2, cross_r1, cross_bridge) == (18, 18, 3)

    # Also measure bounding-box vs orientation certificate split on non-partner pairs
    bbox_certified = 0
    orient_only_certified = 0
    for i in range(m):
        u1, v1 = edges_from_table[i]
        x1a, y1a = pts[u1]
        x1b, y1b = pts[v1]
        for j in range(i + 1, m):
            if partner_map.get(i) == j:
                continue
            u2, v2 = edges_from_table[j]
            x2a, y2a = pts[u2]
            x2b, y2b = pts[v2]
            if (max(x1a, x1b) < min(x2a, x2b) or max(x2a, x2b) < min(x1a, x1b) or
                    max(y1a, y1b) < min(y2a, y2b) or max(y2a, y2b) < min(y1a, y1b)):
                bbox_certified += 1
            else:
                orient_only_certified += 1
    t_geom = time.perf_counter() - t_geom0

    # 3. Chromatic number verification: chi(G) = 6
    t_col0 = time.perf_counter()
    k6_edges = [(a, b) for a in range(6) for b in range(a + 1, 6) if b in adj[a]]
    assert len(k6_edges) == 15, "Vertices 0..5 do not form K_6!"
    col5 = find_k_coloring(n, adj, 5)
    assert col5 is None, "Unexpected 5-coloring found!"
    col6 = find_k_coloring(n, adj, 6)
    assert col6 is not None, "Failed to find a 6-coloring!"
    assert all(0 <= c < 6 for c in col6)
    assert all(col6[u] != col6[v] for (u, v) in edges_from_table), "Invalid 6-coloring!"
    # Also check chromatic number of a single augmented rhombicuboctahedron R+
    col4_r = find_k_coloring(24, adj_r2, 4)
    col5_r = find_k_coloring(24, adj_r2, 5)
    chi_R = 4 if col4_r is not None else (5 if col5_r is not None else 6)
    t_col = time.perf_counter() - t_col0

    total_time = time.perf_counter() - t0
    report = {
        "proof_file": os.path.basename(lean_path),
        "proof_sha256": hygiene["sha256"],
        "static_hygiene": {
            "lines": hygiene["lines"],
            "bytes": hygiene["bytes"],
            "theorem_and_lemma_count": hygiene["theorem_and_lemma_count"],
            "definition_count": hygiene["definition_count"],
            "instance_count": hygiene["instance_count"],
            "forbidden_token_hits": hygiene["forbidden_token_hits"],
            "clean": hygiene["clean"],
        },
        "graph_invariants": {
            "vertices": n,
            "edges": m,
            "min_degree": min(degrees),
            "max_degree": max(degrees),
            "degree_histogram": deg_hist,
            "average_degree": f"{2 * m}/{n} = {2 * m / n:.3f}",
            "vertex_connectivity_kappa_G": kappa_G,
            "example_minimum_vertex_cut_G": min_cut_G,
            "is_seven_connected": kappa_G >= 7,
            "component_R2_plus_vertices": 24,
            "component_R2_plus_edges": len(e_r2),
            "component_R1_plus_vertices": 24,
            "component_R1_plus_edges": len(e_r1),
            "bridge_edges": len(e_bridge),
            "augmented_rhombicuboctahedron_regularity": 7,
            "augmented_rhombicuboctahedron_kappa": kappa_R,
            "augmented_rhombicuboctahedron_chi": chi_R,
        },
        "geometric_1_planarity_verification": {
            "distinct_integer_coordinates": len(set(pts)),
            "x_range": [min(px.values()), max(px.values())],
            "y_range": [min(py.values()), max(py.values())],
            "vertex_edge_pairs_checked": n * m,
            "vertex_on_open_edge_violations": vert_on_edge_hits,
            "unordered_edge_pairs_checked": total_edge_pairs,
            "exact_crossing_pairs": len(exact_crossings),
            "crossed_edges": 2 * len(exact_crossings),
            "uncrossed_edges": m - 2 * len(exact_crossings),
            "max_crossings_per_edge": max(cross_count_per_edge),
            "crossings_by_region": {
                "outer_R2_plus": cross_r2,
                "inner_R1_plus": cross_r1,
                "K6_bridge_trapezoids": cross_bridge,
            },
            "matches_lean_partner_involution": exact_crossings == partner_pairs,
            "non_crossing_pairs_bbox_certified": bbox_certified,
            "non_crossing_pairs_orient_only_certified": orient_only_certified,
            "elapsed_sec": round(t_geom, 4),
        },
        "chromatic_verification": {
            "clique_K6_vertices": [0, 1, 2, 3, 4, 5],
            "clique_K6_edges_verified": len(k6_edges),
            "five_colorable": False,
            "six_colorable": True,
            "exact_chromatic_number": 6,
            "witness_6_coloring": col6,
            "elapsed_sec": round(t_col, 4),
        },
        "total_elapsed_sec": round(total_time, 4),
        "verdict": "PASS",
    }

    os.makedirs(os.path.dirname(out_json) or ".", exist_ok=True)
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
