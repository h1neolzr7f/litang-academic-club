#!/usr/bin/env python3
"""Stage 1: Independent Exact Verification of the mo-480706 Proof Artifact.

Pure Python 3 standard library only (zero code shared with Lean 4).
Independently verifies:
  1. Static Lean 4 hygiene of lean/mo-480706.lean and
     lean/OMAStatements/S_mo_480706.lean (SHA-256 digests, line/byte/declaration
     counts, zero forbidden tokens).
  2. Verbatim recursive evaluation of Lean's `continuations` recurrence vs.
     exhaustive enumeration of `CornerPaths n` on square grids (n+1) x (n+1)
     for m = n + 1 in {1, 2, 3, 4, 5}, plus general-graph validation of
     `card_contList` on undirected and asymmetric directed graphs with
     arbitrary step budgets k and vertex pools S.
  3. Complete structural analysis of CornerPaths on 3x3 (2 paths) and 5x5
     (104 paths): diagonal reflection involution, 180-degree reversal
     involution, anti-diagonal reversal involution, exact orbit decomposition
     under the Klein four-group V_4, and exact 90-degree turn-count histogram.
  4. Independent frontier transfer-matrix dynamic programming (plug-connectivity
     encoding, sharing zero code with `continuations`) computing exact
     corner-to-corner Hamiltonian path counts on square grids up to 9x9
     (matching OEIS A001184: 1, 2, 104, 111712, 2688307514) and rectangular
     grids r x c up to 6x6 (matching OEIS A333580), plus checkerboard parity
     verification on all even-side square grids.
"""
from collections import Counter, defaultdict
from datetime import datetime, timezone
import hashlib
import json
import math
import os
import re
import sys
import time


# ---------- 1. Static Lean 4 Hygiene ----------

FORBIDDEN_PATTERNS = {
    "sorry": r"\bsorry\b",
    "admit": r"\badmit\b",
    "axiom": r"^\s*(?:private\s+)?axiom\b",
    "native_decide": r"\bnative_decide\b",
    "unsafe": r"\bunsafe\b",
    "implemented_by": r"\bimplemented_by\b",
    "extern": r"@\[extern\b",
    "partial": r"^\s*(?:private\s+)?partial\s+def\b",
}


def strip_lean_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    src = re.sub(r"--[^\n]*", "", src)
    return src


def audit_lean_hygiene(proof_path: str, stmt_path: str) -> dict:
    proof_bytes = open(proof_path, "rb").read()
    stmt_bytes = open(stmt_path, "rb").read()
    proof_src = proof_bytes.decode("utf-8")
    stmt_src = stmt_bytes.decode("utf-8")
    proof_clean = strip_lean_comments(proof_src)

    forbidden_hits = {}
    for name, pat in FORBIDDEN_PATTERNS.items():
        hits = re.findall(pat, proof_clean, flags=re.MULTILINE)
        if hits:
            forbidden_hits[name] = len(hits)

    thm_lemma_decls = re.findall(
        r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.']+)",
        proof_clean,
        flags=re.MULTILINE,
    )
    def_decls = re.findall(
        r"^\s*(?:private\s+|protected\s+)?(?:def|abbrev|structure|inductive)\s+([A-Za-z0-9_.']+)",
        proof_clean,
        flags=re.MULTILINE,
    )
    inst_decls = re.findall(
        r"^\s*(?:private\s+|local\s+)?instance\b",
        proof_clean,
        flags=re.MULTILINE,
    )

    stmt_clean = strip_lean_comments(stmt_src)
    stmt_defs = re.findall(
        r"^\s*(?:def|abbrev|structure|inductive)\s+([A-Za-z0-9_.']+)",
        stmt_clean,
        flags=re.MULTILINE,
    )
    stmt_thms = re.findall(
        r"^\s*(?:theorem|lemma)\s+([A-Za-z0-9_.']+)",
        stmt_clean,
        flags=re.MULTILINE,
    )

    has_solution_sig = bool(
        re.search(r"theorem\s+OMA\.solution\s*:\s*type_of%\s*@OMA\.S_mo_480706\.main", proof_clean)
    )
    assert len(forbidden_hits) == 0, f"Forbidden Lean tokens found: {forbidden_hits}"
    assert has_solution_sig, "OMA.solution signature mismatch!"

    return {
        "proof_sha256": hashlib.sha256(proof_bytes).hexdigest(),
        "statement_sha256": hashlib.sha256(stmt_bytes).hexdigest(),
        "proof_lines": len(proof_src.splitlines()),
        "proof_bytes": len(proof_bytes),
        "statement_lines": len(stmt_src.splitlines()),
        "statement_bytes": len(stmt_bytes),
        "theorem_and_lemma_count": len(thm_lemma_decls),
        "theorem_and_lemma_names": thm_lemma_decls,
        "definition_count": len(def_decls),
        "definition_names": def_decls,
        "instance_count": len(inst_decls),
        "statement_definition_names": stmt_defs,
        "statement_theorem_names": stmt_thms,
        "forbidden_token_hits": forbidden_hits,
        "oma_solution_signature_exact": has_solution_sig,
    }


# ---------- 2. Verbatim Lean `continuations` & Exhaustive `CornerPaths` ----------

def lattice_adj(u: tuple[int, int], v: tuple[int, int]) -> bool:
    return abs(u[0] - v[0]) + abs(u[1] - v[1]) == 1


def grid_neighbors(m: int) -> dict[tuple[int, int], list[tuple[int, int]]]:
    nbrs = {}
    for x in range(m):
        for y in range(m):
            ns = []
            for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
                nx, ny = x + dx, y + dy
                if 0 <= nx < m and 0 <= ny < m:
                    ns.append((nx, ny))
            nbrs[(x, y)] = ns
    return nbrs


def continuations_recursive(adj_map: dict, dest, k: int, u, S_mask: int, idx_of: dict, vert_of: list, memo: dict | None = None) -> int:
    """Verbatim mirror of Lean's `continuations adj dest k u S` using integer bitmasks for S."""
    if k == 0:
        return 1 if u == dest else 0
    if memo is not None:
        key = (k, u, S_mask)
        if key in memo:
            return memo[key]
    total = 0
    for v in adj_map[u]:
        bit = 1 << idx_of[v]
        if S_mask & bit:
            total += continuations_recursive(adj_map, dest, k - 1, v, S_mask ^ bit, idx_of, vert_of, memo)
    if memo is not None:
        memo[key] = total
    return total


def enumerate_corner_paths(m: int) -> list[list[tuple[int, int]]]:
    """Independently enumerate ALL elements of CornerPaths (m - 1) as full vertex lists [(0,0), ...]."""
    dest = (m - 1, m - 1)
    target_len = m * m
    nbrs = grid_neighbors(m)
    paths = []
    visited = {(0, 0)}
    path = [(0, 0)]

    def dfs(u: tuple[int, int]):
        if len(path) == target_len:
            if u == dest:
                paths.append(list(path))
            return
        if u == dest:
            return
        for v in nbrs[u]:
            if v not in visited:
                visited.add(v)
                path.append(v)
                dfs(v)
                path.pop()
                visited.remove(v)

    dfs((0, 0))

    # Independently assert every CornerPaths predicate from S_mo_480706.lean
    for full in paths:
        tail = full[1:]
        assert full[0] == (0, 0)
        assert len(tail) == m * m - 1
        assert len(set(full)) == m * m
        assert full[-1] == dest
        for a, b in zip(full, full[1:]):
            assert lattice_adj(a, b)
    assert len(set(tuple(p) for p in paths)) == len(paths)
    return paths


def verify_small_grids_and_general_graphs() -> dict:
    # A. Grid sizes m = 1..5 (n = 0..4)
    grid_checks = []
    paths_3x3 = []
    paths_5x5 = []
    for m in range(1, 6):
        n = m - 1
        verts = [(x, y) for x in range(m) for y in range(m)]
        idx_of = {v: i for i, v in enumerate(verts)}
        nbrs = grid_neighbors(m)
        full_mask = (1 << len(verts)) - 1
        init_S = full_mask ^ (1 << idx_of[(0, 0)])
        k = m * m - 1
        dest = (n, n)

        # Unmemoized verbatim recursion for m <= 4; memoized for m = 5 (bit-exact same recurrence)
        c_unmemo = None
        if m <= 4:
            c_unmemo = continuations_recursive(nbrs, dest, k, (0, 0), init_S, idx_of, verts, memo=None)
        memo = {}
        c_memo = continuations_recursive(nbrs, dest, k, (0, 0), init_S, idx_of, verts, memo=memo)
        if c_unmemo is not None:
            assert c_unmemo == c_memo

        paths = enumerate_corner_paths(m)
        assert len(paths) == c_memo, f"Mismatch on {m}x{m}: {len(paths)} vs {c_memo}"
        if m % 2 == 0:
            assert c_memo == 0, f"Even grid {m}x{m} should have 0 opposite-corner Hamiltonian paths!"
        if m == 3:
            paths_3x3 = paths
        elif m == 5:
            paths_5x5 = paths

        grid_checks.append({
            "n": n,
            "grid_side_m": m,
            "parity": "odd" if m % 2 == 1 else "even",
            "steps_k": k,
            "corner_paths_count": len(paths),
            "continuations_count": c_memo,
            "unmemoized_checked": c_unmemo is not None,
            "memo_states_visited": len(memo),
            "match": len(paths) == c_memo,
        })

    # B. Structural analysis of 3x3 and 5x5 paths
    def analyze_paths(m: int, paths: list[list[tuple[int, int]]]) -> dict:
        n = m - 1
        pset = {tuple(p) for p in paths}
        # Symmetries of opposite-corner Hamiltonian paths:
        # sigma_diag: (x, y) -> (y, x) (preserves (0,0) and (n,n))
        # sigma_rot180_rev: reverse path and apply (x, y) -> (n - x, n - y)
        # sigma_antidiag_rev: reverse path and apply (x, y) -> (n - y, n - x)
        def diag(p):
            return tuple((y, x) for (x, y) in p)

        def rot180_rev(p):
            return tuple((n - x, n - y) for (x, y) in reversed(p))

        def antidiag_rev(p):
            return tuple((n - y, n - x) for (x, y) in reversed(p))

        fix_diag = 0
        fix_rot180 = 0
        fix_antidiag = 0
        orbit_sizes = Counter()
        seen = set()
        turn_hist = Counter()
        first_step_counts = Counter()

        for p in paths:
            tp = tuple(p)
            d_p = diag(tp)
            r_p = rot180_rev(tp)
            a_p = antidiag_rev(tp)
            assert d_p in pset and r_p in pset and a_p in pset
            if d_p == tp:
                fix_diag += 1
            if r_p == tp:
                fix_rot180 += 1
            if a_p == tp:
                fix_antidiag += 1
            if tp not in seen:
                orb = {tp, d_p, r_p, a_p}
                seen.update(orb)
                orbit_sizes[len(orb)] += 1

            # Count 90-degree turns
            turns = 0
            for i in range(1, len(p) - 1):
                dx1, dy1 = p[i][0] - p[i - 1][0], p[i][1] - p[i - 1][1]
                dx2, dy2 = p[i + 1][0] - p[i][0], p[i + 1][1] - p[i][1]
                if (dx1, dy1) != (dx2, dy2):
                    turns += 1
            turn_hist[turns] += 1
            if len(p) > 1:
                first_step_counts["East" if p[1] == (1, 0) else "North"] += 1

        return {
            "grid_side_m": m,
            "total_paths": len(paths),
            "first_step_distribution": dict(first_step_counts),
            "fixed_under_diagonal_reflection": fix_diag,
            "fixed_under_180deg_rotation_reversal": fix_rot180,
            "fixed_under_antidiagonal_reversal": fix_antidiag,
            "v4_orbit_size_distribution": {str(k): v for k, v in sorted(orbit_sizes.items())},
            "v4_total_orbits": sum(orbit_sizes.values()),
            "min_turns": min(turn_hist),
            "max_turns": max(turn_hist),
            "turn_count_histogram": {str(k): v for k, v in sorted(turn_hist.items())},
        }

    struct_3x3 = analyze_paths(3, paths_3x3)
    struct_5x5 = analyze_paths(5, paths_5x5)

    # C. General-graph verification of `card_contList` (arbitrary adj, k, u, dest, S)
    general_cases = [
        {
            "name": "Complete graph K_5 (Hamiltonian k=4)",
            "verts": list(range(5)),
            "edges": [(i, j) for i in range(5) for j in range(5) if i != j],
            "u": 0, "dest": 4, "k": 4, "S": [1, 2, 3, 4],
            "expected": 6,  # 3!
        },
        {
            "name": "Complete graph K_6 (non-Hamiltonian k=3)",
            "verts": list(range(6)),
            "edges": [(i, j) for i in range(6) for j in range(6) if i != j],
            "u": 0, "dest": 5, "k": 3, "S": [1, 2, 3, 4, 5],
            "expected": 12,  # 4 * 3
        },
        {
            "name": "Asymmetric directed tournament on 5 vertices (k=4)",
            "verts": list(range(5)),
            "edges": [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3), (2, 4), (3, 1), (3, 4), (1, 4)],
            "u": 0, "dest": 4, "k": 4, "S": [1, 2, 3, 4],
            "expected": None,
        },
        {
            "name": "Base case k=0 with u=dest",
            "verts": [0, 1, 2],
            "edges": [(0, 1)],
            "u": 1, "dest": 1, "k": 0, "S": [0, 2],
            "expected": 1,
        },
        {
            "name": "Base case k=0 with u!=dest",
            "verts": [0, 1, 2],
            "edges": [(0, 1)],
            "u": 0, "dest": 1, "k": 0, "S": [1, 2],
            "expected": 0,
        },
        {
            "name": "Rectangular 3x4 grid opposite-corner (k=11)",
            "verts": [(x, y) for x in range(3) for y in range(4)],
            "edges": [
                ((x, y), (nx, ny))
                for x in range(3) for y in range(4)
                for nx, ny in ((x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1))
                if 0 <= nx < 3 and 0 <= ny < 4
            ],
            "u": (0, 0), "dest": (2, 3), "k": 11,
            "S": [(x, y) for x in range(3) for y in range(4) if (x, y) != (0, 0)],
            "expected": 4,  # OEIS A333580 T(3,4) = 4!
        },
    ]

    general_results = []
    for case in general_cases:
        verts = case["verts"]
        idx_of = {v: i for i, v in enumerate(verts)}
        adj_map = {v: [] for v in verts}
        for a, b in case["edges"]:
            adj_map[a].append(b)
        S_set = set(case["S"])
        S_mask = 0
        for v in S_set:
            S_mask |= (1 << idx_of[v])

        # 1) Recursive continuations (unmemoized)
        c_val = continuations_recursive(adj_map, case["dest"], case["k"], case["u"], S_mask, idx_of, verts, memo=None)

        # 2) Direct enumeration of ContList elements
        cont_elems = []
        def gen_cont(curr, rem_k, cur_list, used):
            if rem_k == 0:
                if curr == case["dest"]:
                    cont_elems.append(tuple(cur_list))
                return
            for nxt in adj_map[curr]:
                if nxt in S_set and nxt not in used:
                    used.add(nxt)
                    cur_list.append(nxt)
                    gen_cont(nxt, rem_k - 1, cur_list, used)
                    cur_list.pop()
                    used.remove(nxt)

        gen_cont(case["u"], case["k"], [], set())
        assert len(cont_elems) == len(set(cont_elems)) == c_val
        if case["expected"] is not None:
            assert c_val == case["expected"], f"Case {case['name']}: got {c_val}, expected {case['expected']}"
        general_results.append({
            "name": case["name"],
            "k": case["k"],
            "contList_card": len(cont_elems),
            "continuations": c_val,
            "match": len(cont_elems) == c_val,
        })

    return {
        "small_square_grids": grid_checks,
        "explicit_3x3_paths": paths_3x3,
        "structure_3x3": struct_3x3,
        "structure_5x5": struct_5x5,
        "general_graph_card_contList_checks": general_results,
    }


# ---------- 3. Independent Frontier Transfer-Matrix DP (Plug-Connectivity) ----------

def count_hamiltonian_corner_paths_dp(rows: int, cols: int) -> tuple[int, int]:
    """Independent plug-connectivity frontier DP for opposite-corner Hamiltonian paths
    on the rows x cols grid graph from (0, 0) to (rows - 1, cols - 1).

    Completely independent of Lean's recursive `continuations`: sweeps cell by cell
    (r = 0..rows-1, c = 0..cols-1), maintaining the canonical non-crossing matching
    of active path plugs along a frontier of length `cols + 1`:
      - 0: no edge crossing this frontier slot
      - positive integer label (>= 1): active path endpoint; two slots sharing a
        label are endpoints of the same open path segment; a singleton label is an
        endpoint of the path anchored at (0, 0) (which must terminate at (rows-1, cols-1)).

    Returns (exact_count, peak_frontier_states).
    """
    if rows == 1 and cols == 1:
        return (1, 1)

    def canonicalize(state: list[int]) -> tuple[int, ...]:
        remap = {}
        nxt = 1
        out = []
        for x in state:
            if x == 0:
                out.append(0)
            else:
                if x not in remap:
                    remap[x] = nxt
                    nxt += 1
                out.append(remap[x])
        return tuple(out)

    # Frontier has cols + 1 slots: slots 0..cols-1 are vertical edges entering
    # columns 0..cols-1 of the current row; slot `cols` is unused at row start,
    # shifted to track the horizontal edge entering column c.
    # Specifically, before processing cell (r, c):
    #   slots 0..c-1   : vertical edges leaving row r, cols 0..c-1 (downward)
    #   slot  c        : horizontal edge leaving cell (r, c-1) to (r, c) (rightward)
    #   slots c+1..cols: vertical edges leaving row r-1, cols c..cols-1 (downward)
    # At cell (r, c): left = state[c], up = state[c + 1]; after processing cell (r, c),
    #   new state[c] = down, new state[c + 1] = right.
    dp = {(0,) * (cols + 1): 1}
    peak_states = 1

    for r in range(rows):
        # Row transition: shift frontier right by 1 (left border has no incoming horizontal edge)
        if r > 0:
            ndp = defaultdict(int)
            for st, cnt in dp.items():
                if st[cols] == 0:  # no edge exiting right border of previous row
                    ndp[(0,) + st[:cols]] += cnt
            dp = ndp
            peak_states = max(peak_states, len(dp))

        for c in range(cols):
            is_start = (r == 0 and c == 0)
            is_end = (r == rows - 1 and c == cols - 1)
            can_down = (r < rows - 1)
            can_right = (c < cols - 1)
            ndp = defaultdict(int)

            for st, cnt in dp.items():
                left = st[c]
                up = st[c + 1]

                if is_start or is_end:
                    # Endpoint vertex must have total degree 1.
                    if is_start:
                        # left == 0 and up == 0 always at (0,0)
                        # Assign a fresh singleton label (never paired with another slot)
                        fresh = 1
                        if can_down:
                            nst = list(st)
                            nst[c] = fresh
                            nst[c + 1] = 0
                            ndp[canonicalize(nst)] += cnt
                        if can_right:
                            nst = list(st)
                            nst[c] = 0
                            nst[c + 1] = fresh
                            ndp[canonicalize(nst)] += cnt
                    else:
                        # is_end: must have exactly one incoming edge (left or up),
                        # zero outgoing edges, and all other frontier slots must be 0
                        # (so no disconnected components remain!).
                        if (left != 0) ^ (up != 0):
                            # Check that no other slot is nonzero
                            if all(st[i] == 0 for i in range(cols + 1) if i != c and i != c + 1):
                                ndp[(0,) * (cols + 1)] += cnt
                else:
                    # Interior vertex must have total degree 2.
                    if left == 0 and up == 0:
                        # Must open a new pair (down & right)
                        if can_down and can_right:
                            fresh = max(st) + 1
                            nst = list(st)
                            nst[c] = fresh
                            nst[c + 1] = fresh
                            ndp[canonicalize(nst)] += cnt
                    elif left != 0 and up == 0:
                        # Continue `left` either down or right
                        if can_down:
                            nst = list(st)
                            nst[c] = left
                            nst[c + 1] = 0
                            ndp[canonicalize(nst)] += cnt
                        if can_right:
                            nst = list(st)
                            nst[c] = 0
                            nst[c + 1] = left
                            ndp[canonicalize(nst)] += cnt
                    elif left == 0 and up != 0:
                        # Continue `up` either down or right
                        if can_down:
                            nst = list(st)
                            nst[c] = up
                            nst[c + 1] = 0
                            ndp[canonicalize(nst)] += cnt
                        if can_right:
                            nst = list(st)
                            nst[c] = 0
                            nst[c + 1] = up
                            ndp[canonicalize(nst)] += cnt
                    else:
                        # left != 0 and up != 0: merge them!
                        # Cannot merge if left == up (that would close a cycle!).
                        if left != up:
                            nst = list(st)
                            nst[c] = 0
                            nst[c + 1] = 0
                            # Relabel all occurrences of `up` to `left`
                            for i in range(cols + 1):
                                if nst[i] == up:
                                    nst[i] = left
                            ndp[canonicalize(nst)] += cnt

            dp = ndp
            peak_states = max(peak_states, len(dp))

    return (dp.get((0,) * (cols + 1), 0), peak_states)


def verify_transfer_matrix_oeis() -> dict:
    # Exact OEIS A001184 values for odd square grids (2r+1) x (2r+1), r = 0..4
    oeis_a001184 = {
        1: 1,
        3: 2,
        5: 104,
        7: 111712,
        9: 2688307514,
    }
    square_results = []
    for m in range(1, 10):
        t0 = time.perf_counter()
        cnt, peak = count_hamiltonian_corner_paths_dp(m, m)
        dt = time.perf_counter() - t0
        if m % 2 == 0:
            assert cnt == 0, f"Even square grid {m}x{m} nonzero: {cnt}"
        else:
            assert cnt == oeis_a001184[m], f"OEIS A001184 mismatch at m={m}: {cnt} vs {oeis_a001184[m]}"
        eff_root = round(cnt ** (1.0 / (m * m)), 6) if cnt > 0 else 0.0
        square_results.append({
            "n": m - 1,
            "grid_side_m": m,
            "vertices": m * m,
            "steps_k": m * m - 1,
            "parity": "odd" if m % 2 == 1 else "even",
            "count": cnt,
            "effective_growth_root_H_pow_1_over_m2": eff_root,
            "peak_frontier_states": peak,
            "elapsed_sec": round(dt, 4),
            "matches_oeis_A001184": (cnt == oeis_a001184[m]) if m % 2 == 1 else (cnt == 0),
        })

    # Rectangular table r x c for 1 <= r, c <= 6 (cross-checked against OEIS A333580)
    # Known exact values of A333580 T(r, c) for 1 <= r <= c <= 6:
    # Parity condition: opposite corners (0,0) and (r-1, c-1) have color difference
    # (r + c) mod 2; a Hamiltonian path has r*c - 1 edges.
    # For path to exist, we need (r*c - 1) == (r + c - 2) mod 2  <=>  r*c + r + c is odd
    # <=> (r+1)*(c+1) is even <=> NOT (r even and c even)!
    # Wait: check (2, 3): r*c - 1 = 5 (odd), (r-1)+(c-1) = 3 (odd) => POSSIBLE! Indeed T(2,3) = 1.
    # Check (2, 2): r*c - 1 = 3 (odd), (1+1) = 2 (even) => IMPOSSIBLE! T(2,2) = 0.
    # Check (2, 4): r*c - 1 = 7 (odd), (1+3) = 4 (even) => IMPOSSIBLE! T(2,4) = 0.
    # So opposite-corner parity requires (r*c - 1) == (r + c) mod 2 <=> r and c NOT both even
    # wait: if r=2, c=4: r*c-1=7 (odd), r+c-2=4 (even) -> fails.
    # If r=2, c=3: r*c-1=5 (odd), r+c-2=3 (odd) -> passes!
    # In general: r*c - 1 == r + c - 2 (mod 2) <=> (r-1)*(c-1) == 0 (mod 2) <=> r is odd OR c is odd!
    rect_table = {}
    for r in range(1, 7):
        row_vals = []
        for c in range(1, 7):
            cnt, _ = count_hamiltonian_corner_paths_dp(r, c)
            if (r % 2 == 0) and (c % 2 == 0):
                assert cnt == 0, f"Even-even grid {r}x{c} must be 0, got {cnt}"
            row_vals.append(cnt)
        rect_table[str(r)] = row_vals

    # Symmetry check T(r, c) == T(c, r) and exact A333580 antidiagonal check
    for r in range(1, 7):
        for c in range(1, 7):
            assert rect_table[str(r)][c - 1] == rect_table[str(c)][r - 1]

    # Antidiagonals of A333580 for s = r + c = 2..8:
    # s=2: [1]; s=3: [1,1]; s=4: [1,0,1]; s=5: [1,1,1,1]; s=6: [1,0,2,0,1];
    # s=7: [1,1,4,4,1,1]; s=8: [1,0,8,0,8,0,1] (first 6x6 covers up to r,c<=6)
    expected_rect = {
        (1, 1): 1, (1, 2): 1, (1, 3): 1, (1, 4): 1, (1, 5): 1, (1, 6): 1,
        (2, 2): 0, (2, 3): 1, (2, 4): 0, (2, 5): 1, (2, 6): 0,
        (3, 3): 2, (3, 4): 4, (3, 5): 8, (3, 6): 16,
        (4, 4): 0, (4, 5): 20, (4, 6): 0,
        (5, 5): 104, (5, 6): 378,
        (6, 6): 0,
    }
    for (r, c), exp in expected_rect.items():
        assert rect_table[str(r)][c - 1] == exp, f"A333580 mismatch at ({r},{c}): {rect_table[str(r)][c-1]} vs {exp}"

    return {
        "square_grids_1x1_to_9x9": square_results,
        "rectangular_table_1x1_to_6x6": rect_table,
    }


def main():
    if len(sys.argv) < 4:
        print("Usage: 01_verify_artifact.py <proof.lean> <stmt.lean> <out.json>", file=sys.stderr)
        sys.exit(2)
    proof_path, stmt_path, out_path = sys.argv[1], sys.argv[2], sys.argv[3]
    t_start = time.perf_counter()

    hygiene = audit_lean_hygiene(proof_path, stmt_path)
    small_and_general = verify_small_grids_and_general_graphs()
    dp_oeis = verify_transfer_matrix_oeis()

    # Cross-check DP counts against recursive continuations for m = 1..5
    for m in range(1, 6):
        c_rec = small_and_general["small_square_grids"][m - 1]["continuations_count"]
        c_dp = dp_oeis["square_grids_1x1_to_9x9"][m - 1]["count"]
        assert c_rec == c_dp, f"Cross-engine mismatch at m={m}: rec={c_rec}, dp={c_dp}"

    total_sec = round(time.perf_counter() - t_start, 3)

    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": "mo-480706",
        "proof_sha256": hygiene["proof_sha256"],
        "statement_sha256": hygiene["statement_sha256"],
        "elapsed_total_sec": total_sec,
        "static_hygiene": hygiene,
        "recursive_and_structural_verification": small_and_general,
        "transfer_matrix_oeis_verification": dp_oeis,
        "all_checks_passed": True,
    }

    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)

    print(f"[STAGE 1 OK] Verified mo-480706 in {total_sec:.3f}s")
    print(f"  Proof: {hygiene['proof_lines']} lines, {hygiene['proof_bytes']} bytes, "
          f"{hygiene['theorem_and_lemma_count']} thms/lemmas, {hygiene['definition_count']} defs, "
          f"SHA-256={hygiene['proof_sha256']}")
    print(f"  Stmt : {hygiene['statement_lines']} lines, {hygiene['statement_bytes']} bytes, "
          f"SHA-256={hygiene['statement_sha256']}")
    print("  Square grids 1x1..9x9 (OEIS A001184 cross-check):")
    for row in dp_oeis["square_grids_1x1_to_9x9"]:
        print(f"    {row['grid_side_m']}x{row['grid_side_m']} (n={row['n']}): "
              f"count={row['count']:,} | peak_states={row['peak_frontier_states']:,} | {row['elapsed_sec']:.4f}s")
    print("  5x5 structure:", json.dumps(small_and_general["structure_5x5"]))
    print("  6x6 rect table:", json.dumps(dp_oeis["rectangular_table_1x1_to_6x6"]))


if __name__ == "__main__":
    main()
