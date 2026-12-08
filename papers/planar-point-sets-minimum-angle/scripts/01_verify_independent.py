#!/usr/bin/env python3
"""Stage 1: Independent Geometric & Static Hygiene Verification for mo-297137.

Performs:
1. Static Lean 4 kernel hygiene audit on lean/mo-297137.lean (lines, bytes, SHA-256,
   declaration counts, zero sorry/admit/axiom/native_decide/unsafe/implemented_by/extern/partial).
2. Independent Python (stdlib-only) geometric verification for n = 3..12:
   - Exhaustively evaluates all 3 * C(n, 3) triangle angles of the regular n-gon R_n,
     confirming min_angle(R_n) = pi / n (error < 1e-14 rad) with exact multiplicity n(n-2).
   - Verifies strict decrease (min_angle < pi / n) under radial perturbation (eps = 1e-3),
     tangential perturbation (eps = 1e-3), centered interior-point configurations (m = n - 1
     hull vertices for n >= 4), and 20 deterministic seeded random perturbations per n.
   - Independently computes the convex hull (m vertices) and checks the vertex-wedge
     pigeonhole inequality m*(n-2)*theta_min <= sum(interior angles) = (m-2)*pi.
3. Emits reports/verification_report.json using strictly relative paths.
"""
import hashlib
import json
import math
import os
import random
import re
import sys
import time
from datetime import datetime, timezone

PROOF_PATH = sys.argv[1] if len(sys.argv) > 1 else "lean/mo-297137.lean"
OUT_JSON = sys.argv[2] if len(sys.argv) > 2 else "reports/verification_report.json"
STMT_PATH = "lean/OMAStatements/S_mo_297137.lean"


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments(src):
    s = re.sub(r"/-.*?-/", "", src, flags=re.S)
    out = []
    for line in s.splitlines():
        idx = line.find("--")
        out.append(line[:idx] if idx >= 0 else line)
    return "\n".join(out)


def static_hygiene_audit(src):
    code = strip_lean_comments(src)
    forbidden = {}
    for kw in ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern", "partial"):
        hits = re.findall(rf"\b{kw}\b", code)
        if hits:
            forbidden[kw] = len(hits)
    decide_count = len(re.findall(r"\bby\s+decide\b|\bdecide\b", code))
    thm_count = len(
        re.findall(r"^\s*(?:@\[[^\]]+\]\s+)*(?:noncomputable\s+)?(?:theorem|lemma)\s+", code, flags=re.M)
    )
    def_count = len(
        re.findall(r"^\s*(?:@\[[^\]]+\]\s+)*(?:noncomputable\s+)?(?:def|abbrev|structure|inductive)\s+", code, flags=re.M)
    )
    return {
        "lines": len(src.splitlines()),
        "bytes": len(src.encode("utf-8")),
        "forbidden_tokens": forbidden,
        "clean_kernel_hygiene": len(forbidden) == 0,
        "theorem_and_lemma_count": thm_count,
        "definition_count": def_count,
        "decide_occurrences": decide_count,
    }


def angle_at(a, b, c):
    ux, uy = a[0] - b[0], a[1] - b[1]
    vx, vy = c[0] - b[0], c[1] - b[1]
    nu = math.hypot(ux, uy)
    nv = math.hypot(vx, vy)
    cos_val = (ux * vx + uy * vy) / (nu * nv)
    cos_val = max(-1.0, min(1.0, cos_val))
    return math.acos(cos_val)


def smallest_angle_stats(pts):
    """Evaluate all 3*C(n,3) distinct unordered-arm angles angle(a, b, c) with a < c."""
    n = len(pts)
    min_ang = math.pi
    all_angles = []
    for b in range(n):
        pb = pts[b]
        for a in range(n):
            if a == b:
                continue
            pa = pts[a]
            for c in range(a + 1, n):
                if c == b:
                    continue
                ang = angle_at(pa, pb, pts[c])
                all_angles.append(ang)
                if ang < min_ang:
                    min_ang = ang
    count_min = sum(1 for ang in all_angles if abs(ang - min_ang) < 1e-11)
    return min_ang, len(all_angles), count_min


def cross2(o, a, b):
    return (a[0] - o[0]) * (b[1] - o[1]) - (a[1] - o[1]) * (b[0] - o[0])


def convex_hull_ccw(pts):
    """Andrew's monotone chain returning CCW hull vertices."""
    s = sorted(pts)
    lower = []
    for p in s:
        while len(lower) >= 2 and cross2(lower[-2], lower[-1], p) <= 1e-13:
            lower.pop()
        lower.append(p)
    upper = []
    for p in reversed(s):
        while len(upper) >= 2 and cross2(upper[-2], upper[-1], p) <= 1e-13:
            upper.pop()
        upper.append(p)
    return lower[:-1] + upper[:-1]


def verify_hull_wedge_bound(pts, theta_min):
    n = len(pts)
    hull = convex_hull_ccw(pts)
    m = len(hull)
    interior_sum = 0.0
    for k in range(m):
        u = hull[(k - 1) % m]
        w = hull[k]
        wp = hull[(k + 1) % m]
        ang = angle_at(u, w, wp)
        assert (n - 2) * theta_min <= ang + 1e-11, f"Vertex wedge failed: {(n-2)*theta_min} > {ang}"
        interior_sum += ang
    expected_sum = (m - 2) * math.pi
    assert abs(interior_sum - expected_sum) < 1e-10, f"Hull angle sum mismatch: {interior_sum} vs {expected_sum}"
    assert m * (n - 2) * theta_min <= expected_sum + 1e-10
    return m, interior_sum


def regular_ngon(n):
    return [(math.cos(2.0 * math.pi * k / n), math.sin(2.0 * math.pi * k / n)) for k in range(n)]


def run_geometric_verification():
    t0 = time.time()
    per_n = []
    total_triples_checked = 0
    total_perturbed_configs = 0
    all_reg_exact = True
    all_perturbations_strictly_less = True
    all_hull_bounds_hold = True

    for n in range(3, 13):
        target = math.pi / n
        reg = regular_ngon(n)
        reg_min, num_triples, min_mult = smallest_angle_stats(reg)
        expected_triples = 3 * math.comb(n, 3)
        expected_mult = n * (n - 2)
        assert num_triples == expected_triples
        assert min_mult == expected_mult, f"n={n}: expected multiplicity {expected_mult}, got {min_mult}"
        reg_err = abs(reg_min - target)
        assert reg_err < 1e-14, f"n={n}: regular n-gon error {reg_err}"
        m_reg, _ = verify_hull_wedge_bound(reg, reg_min)
        assert m_reg == n
        total_triples_checked += num_triples

        # 1. Radial perturbation of vertex 0 by +1e-3
        rad_pts = list(reg)
        rad_pts[0] = (1.0 + 1e-3, 0.0)
        rad_min, _, _ = smallest_angle_stats(rad_pts)
        verify_hull_wedge_bound(rad_pts, rad_min)
        assert rad_min < target - 1e-7
        total_perturbed_configs += 1

        # 2. Tangential perturbation of vertex 0 by +1e-3 rad
        tan_pts = list(reg)
        tan_pts[0] = (math.cos(1e-3), math.sin(1e-3))
        tan_min, _, _ = smallest_angle_stats(tan_pts)
        verify_hull_wedge_bound(tan_pts, tan_min)
        assert tan_min < target - 1e-7
        total_perturbed_configs += 1

        # 3. Interior-point configuration: regular (n-1)-gon + origin (for n >= 4)
        interior_min = None
        interior_bound = None
        if n >= 4:
            int_pts = regular_ngon(n - 1) + [(0.0, 0.0)]
            interior_min, _, _ = smallest_angle_stats(int_pts)
            m_int, _ = verify_hull_wedge_bound(int_pts, interior_min)
            assert m_int == n - 1
            interior_bound = ((m_int - 2) / (m_int * (n - 2))) * math.pi
            assert interior_min <= interior_bound + 1e-12
            assert interior_min < target - 1e-7
            total_perturbed_configs += 1

        # 4. 20 deterministic seeded random perturbations of scale 1e-2
        rng = random.Random(297137 + n)
        max_rand_min = 0.0
        for _ in range(20):
            p_pts = [(x + rng.uniform(-1e-2, 1e-2), y + rng.uniform(-1e-2, 1e-2)) for (x, y) in reg]
            p_min, _, _ = smallest_angle_stats(p_pts)
            verify_hull_wedge_bound(p_pts, p_min)
            if p_min >= target:
                all_perturbations_strictly_less = False
            assert p_min < target
            if p_min > max_rand_min:
                max_rand_min = p_min
            total_perturbed_configs += 1

        per_n.append({
            "n": n,
            "target_pi_over_n_rad": round(target, 12),
            "target_deg": round(180.0 / n, 6),
            "ordered_angle_triples": num_triples,
            "regular_min_angle_rad": round(reg_min, 12),
            "regular_abs_error_rad": float(f"{reg_err:.3e}"),
            "minimizing_angle_multiplicity": min_mult,
            "radial_pert_1e3_min_rad": round(rad_min, 10),
            "radial_pert_drop_rad": round(target - rad_min, 10),
            "tangential_pert_1e3_min_rad": round(tan_min, 10),
            "tangential_pert_drop_rad": round(target - tan_min, 10),
            "interior_center_min_rad": round(interior_min, 10) if interior_min is not None else None,
            "interior_wedge_ub_rad": round(interior_bound, 10) if interior_bound is not None else None,
            "max_random_pert_ratio": round(max_rand_min / target, 8),
        })

    return {
        "n_range": [3, 12],
        "regular_ngon_triples_checked_total": total_triples_checked,
        "perturbed_and_interior_configs_checked": total_perturbed_configs,
        "all_regular_ngons_exact_pi_over_n": all_reg_exact,
        "all_perturbations_strictly_below_pi_over_n": all_perturbations_strictly_less,
        "all_vertex_wedge_and_hull_bounds_verified": all_hull_bounds_hold,
        "per_n_results": per_n,
        "elapsed_sec": round(time.time() - t0, 4),
    }


def main():
    src = open(PROOF_PATH, encoding="utf-8").read()
    rel_proof = os.path.relpath(PROOF_PATH, ".") if os.path.isabs(PROOF_PATH) else PROOF_PATH
    rel_stmt = STMT_PATH if os.path.isfile(STMT_PATH) else None
    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": "mo-297137",
        "proof_file": rel_proof,
        "proof_sha256": sha256_file(PROOF_PATH),
        "statement_file": rel_stmt,
        "statement_sha256": sha256_file(STMT_PATH) if rel_stmt else None,
        "static_hygiene": static_hygiene_audit(src),
        "independent_geometric_verification": run_geometric_verification(),
    }
    assert report["static_hygiene"]["clean_kernel_hygiene"], "Forbidden tokens found!"
    assert report["independent_geometric_verification"]["all_regular_ngons_exact_pi_over_n"]
    assert report["independent_geometric_verification"]["all_perturbations_strictly_below_pi_over_n"]

    os.makedirs(os.path.dirname(OUT_JSON), exist_ok=True)
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
