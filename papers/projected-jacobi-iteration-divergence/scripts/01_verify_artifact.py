#!/usr/bin/env python3
"""Stage 1: Independent Pure-Python Exact-Arithmetic Verifier for mo-26365.

Zero shared code with Lean 4 or Mathlib; uses only the Python 3 standard library
(fractions.Fraction exact arithmetic) to verify:
  1. Static Lean hygiene (SHA-256 digests, line/byte/declaration counts, zero forbidden tokens,
     exact OMA.disproof signature).
  2. Exact matrix algebra for A, b, yStar, J = I - D^{-1}A, nilpotency J^3 = 0 (rho(J) = 0),
     inverse A^{-1} = I + J + J^2, comparison matrix |J|, and active-face block J_{0,1}.
  3. Unconstrained Jacobi 3-step global convergence across 1,000 exact rational starting points.
  4. Projected Jacobi exponential divergence from x^(0) = 0 (exact closed-form recurrences and
     Lean's inductive linear lower bounds through k = 40), plus LCP(-b, A) infeasibility
     and universal divergence across 1,000 nonnegative starting vectors.
  5. Dimension minimality verification (n = 2 two-step contraction ||F^2(x)-F^2(y)||_inf <= rho(J)^2 ||x-y||_inf
     tested across 500 mixed-sign 2x2 matrices with rho(J) < 1) and Projected Gauss-Seidel comparison.
"""
from __future__ import annotations

from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import json
import math
import os
import random
import re
import sys
import time


FORBIDDEN_TOKENS = ("sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern")

A_INT = [
    [1, -2, 2],
    [-1, 1, -2],
    [1, 2, 1],
]
B_INT = [1, 1, 0]
YSTAR_INT = [11, -2, -7]


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments(src: str) -> str:
    # Remove /- ... -/ block comments and -- line comments
    src = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    src = re.sub(r"--[^\n]*", "", src)
    return src


def verify_static_hygiene(proof_path: str, stmt_path: str) -> dict:
    proof_raw = open(proof_path, "rb").read()
    stmt_raw = open(stmt_path, "rb").read()
    proof_txt = proof_raw.decode("utf-8")
    stmt_txt = stmt_raw.decode("utf-8")

    proof_clean = strip_lean_comments(proof_txt)
    forbidden_hits = {}
    for tok in FORBIDDEN_TOKENS:
        matches = re.findall(rf"\b{re.escape(tok)}\b", proof_clean)
        if matches:
            forbidden_hits[tok] = len(matches)

    thm_re = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", re.MULTILINE)
    def_re = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:def|abbrev|structure|inductive)\s+([A-Za-z0-9_'.]+)", re.MULTILINE)

    proof_thms = thm_re.findall(proof_clean)
    proof_defs = def_re.findall(proof_clean)
    stmt_clean = strip_lean_comments(stmt_txt)
    stmt_thms = thm_re.findall(stmt_clean)
    stmt_defs = def_re.findall(stmt_clean)

    sig_match = bool(
        re.search(r"theorem\s+OMA\.disproof\s*:\s*¬\s*\(\s*type_of%\s*@OMA\.S_mo_26365\.main\s*\)", proof_clean)
    )
    assert len(forbidden_hits) == 0, f"Forbidden tokens found: {forbidden_hits}"
    assert sig_match, "OMA.disproof exact signature mismatch!"

    return {
        "proof_sha256": sha256_file(proof_path),
        "statement_sha256": sha256_file(stmt_path),
        "proof_lines": len(proof_txt.splitlines()),
        "proof_bytes": len(proof_raw),
        "statement_lines": len(stmt_txt.splitlines()),
        "statement_bytes": len(stmt_raw),
        "forbidden_token_hits": forbidden_hits,
        "exact_disproof_signature_match": sig_match,
        "theorem_and_lemma_count": len(proof_thms),
        "theorem_and_lemma_names": proof_thms,
        "definition_count": len(proof_defs),
        "definition_names": proof_defs,
        "statement_theorem_count": len(stmt_thms),
        "statement_definition_count": len(stmt_defs),
        "statement_declaration_names": stmt_defs + stmt_thms,
    }


def mat_mul(M: list[list[Fraction]], N: list[list[Fraction]]) -> list[list[Fraction]]:
    n = len(M)
    return [
        [sum(M[i][k] * N[k][j] for k in range(n)) for j in range(n)]
        for i in range(n)
    ]


def mat_vec(M: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    return [sum(M[i][j] * v[j] for j in range(len(v))) for i in range(len(M))]


def vec_add(u: list[Fraction], v: list[Fraction]) -> list[Fraction]:
    return [a + b for a, b in zip(u, v)]


def det3(M: list[list[Fraction]]) -> Fraction:
    a, b, c = M[0]
    d, e, f = M[1]
    g, h, i = M[2]
    return a * (e * i - f * h) - b * (d * i - f * g) + c * (d * h - e * g)


def charpoly3(M: list[list[Fraction]]) -> list[Fraction]:
    """Return [c3, c2, c1, c0] for det(lambda*I - M) = c3*lambda^3 + c2*lambda^2 + c1*lambda + c0."""
    tr = M[0][0] + M[1][1] + M[2][2]
    m01 = M[0][0] * M[1][1] - M[0][1] * M[1][0]
    m02 = M[0][0] * M[2][2] - M[0][2] * M[2][0]
    m12 = M[1][1] * M[2][2] - M[1][2] * M[2][1]
    s2 = m01 + m02 + m12
    d = det3(M)
    return [Fraction(1), -tr, s2, -d]


def jacobi_step(A: list[list[Fraction]], b: list[Fraction], x: list[Fraction]) -> list[Fraction]:
    n = len(A)
    out = []
    for i in range(n):
        s = sum(A[i][j] * x[j] for j in range(n) if j != i)
        out.append((b[i] - s) / A[i][i])
    return out


def project(x: list[Fraction]) -> list[Fraction]:
    zero = Fraction(0)
    return [v if v > zero else zero for v in x]


def proj_jacobi_step(A: list[list[Fraction]], b: list[Fraction], x: list[Fraction]) -> list[Fraction]:
    return project(jacobi_step(A, b, x))


def proj_gs_step(A: list[list[Fraction]], b: list[Fraction], x: list[Fraction]) -> list[Fraction]:
    n = len(A)
    cur = list(x)
    zero = Fraction(0)
    for i in range(n):
        s = sum(A[i][j] * cur[j] for j in range(n) if j != i)
        val = (b[i] - s) / A[i][i]
        cur[i] = val if val > zero else zero
    return cur


def poly_largest_real_root(coeffs: list[Fraction], lo: float, hi: float) -> float:
    def f(t: float) -> float:
        r = 0.0
        for c in coeffs:
            r = r * t + float(c)
        return r
    assert f(lo) < 0 < f(hi)
    for _ in range(100):
        mid = 0.5 * (lo + hi)
        if f(mid) < 0:
            lo = mid
        else:
            hi = mid
    return 0.5 * (lo + hi)


def verify_matrix_algebra() -> dict:
    A = [[Fraction(v) for v in row] for row in A_INT]
    b = [Fraction(v) for v in B_INT]
    y_star = [Fraction(v) for v in YSTAR_INT]
    I3 = [[Fraction(1 if i == j else 0) for j in range(3)] for i in range(3)]

    diag_nonzero = all(A[i][i] != 0 for i in range(3))
    diag_all_one = all(A[i][i] == 1 for i in range(3))
    det_A = det3(A)
    assert diag_nonzero and diag_all_one and det_A == 1

    # J = I - D^{-1} A
    J = [[I3[i][j] - A[i][j] / A[i][i] for j in range(3)] for i in range(3)]
    J2 = mat_mul(J, J)
    J3 = mat_mul(J2, J)
    zero3 = [[Fraction(0) for _ in range(3)] for _ in range(3)]
    assert J2 != zero3
    assert J3 == zero3

    cp_J = charpoly3(J)
    assert cp_J == [Fraction(1), Fraction(0), Fraction(0), Fraction(0)]

    # Exact inverse A^{-1} = I + J + J^2
    A_inv = [[I3[i][j] + J[i][j] + J2[i][j] for j in range(3)] for i in range(3)]
    assert mat_mul(A, A_inv) == I3
    assert mat_mul(A_inv, A) == I3
    assert mat_vec(A_inv, b) == y_star
    assert mat_vec(A, y_star) == b
    assert jacobi_step(A, b, y_star) == y_star

    # Entrywise absolute matrix |J|
    abs_J = [[abs(J[i][j]) for j in range(3)] for i in range(3)]
    cp_abs_J = charpoly3(abs_J)
    rho_abs_J = poly_largest_real_root(cp_abs_J, 2.0, 4.0)

    # Comparison matrix M(A) = I - |J|
    comp_A = [[I3[i][j] - abs_J[i][j] for j in range(3)] for i in range(3)]
    det_comp_A = det3(comp_A)

    # Principal 2x2 subblock J_{0,1}
    J01 = [[J[0][0], J[0][1]], [J[1][0], J[1][1]]]
    J01_sq = mat_mul(J01, J01)
    assert J01_sq == [[Fraction(2), Fraction(0)], [Fraction(0), Fraction(2)]]

    # Unconstrained Gauss-Seidel matrix G = -(D+L)^{-1} U
    # (D+L) = [[1,0,0],[-1,1,0],[1,2,1]] -> (D+L)^{-1} = [[1,0,0],[1,1,0],[-3,-2,1]]
    U = [[Fraction(0), Fraction(-2), Fraction(2)],
         [Fraction(0), Fraction(0), Fraction(-2)],
         [Fraction(0), Fraction(0), Fraction(0)]]
    DL_inv = [[Fraction(1), Fraction(0), Fraction(0)],
              [Fraction(1), Fraction(1), Fraction(0)],
              [Fraction(-3), Fraction(-2), Fraction(1)]]
    neg_U = [[-v for v in row] for row in U]
    G_gs = mat_mul(DL_inv, neg_U)
    cp_G_gs = charpoly3(G_gs)
    # eigenvalues of G_gs: lambda=0 and quadratic factor
    # c3*l^3 + c2*l^2 + c1*l + c0 = l*(l^2 + c2*l + c1) since c0 = 0
    assert cp_G_gs[3] == 0
    disc_gs = float(cp_G_gs[1] ** 2 - 4 * cp_G_gs[2])
    if disc_gs >= 0:
        r1 = (-float(cp_G_gs[1]) + math.sqrt(disc_gs)) / 2.0
        r2 = (-float(cp_G_gs[1]) - math.sqrt(disc_gs)) / 2.0
        rho_gs = max(abs(r1), abs(r2))
    else:
        rho_gs = math.sqrt(float(cp_G_gs[2]))

    return {
        "A": A_INT,
        "b": B_INT,
        "yStar": YSTAR_INT,
        "det_A": int(det_A),
        "A_diag_all_one": diag_all_one,
        "J": [[int(v) for v in row] for row in J],
        "J2": [[int(v) for v in row] for row in J2],
        "J3_is_zero": J3 == zero3,
        "nilpotency_index": 3,
        "charpoly_J": [int(c) for c in cp_J],
        "spectral_radius_J": 0,
        "A_inverse": [[int(v) for v in row] for row in A_inv],
        "AyStar_eq_b": True,
        "jacobi_yStar_eq_yStar": True,
        "abs_J": [[int(v) for v in row] for row in abs_J],
        "charpoly_abs_J": [int(c) for c in cp_abs_J],
        "spectral_radius_abs_J": round(rho_abs_J, 10),
        "det_comparison_matrix_MA": int(det_comp_A),
        "is_H_matrix": False,
        "active_submatrix_J01": [[int(v) for v in row] for row in J01],
        "active_submatrix_J01_sq": [[int(v) for v in row] for row in J01_sq],
        "spectral_radius_J01_exact": "sqrt(2)",
        "spectral_radius_J01_approx": round(math.sqrt(2.0), 10),
        "unconstrained_GS_matrix": [[int(v) for v in row] for row in G_gs],
        "unconstrained_GS_charpoly": [int(c) for c in cp_G_gs],
        "unconstrained_GS_spectral_radius": round(rho_gs, 10),
    }


def verify_unconstrained_jacobi(num_starts: int = 1000) -> dict:
    A = [[Fraction(v) for v in row] for row in A_INT]
    b = [Fraction(v) for v in B_INT]
    y_star = [Fraction(v) for v in YSTAR_INT]

    rng = random.Random(26365)
    starts = [
        [Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(1), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(1)],
        [Fraction(5), Fraction(-3), Fraction(4)],
        [Fraction(-10), Fraction(7), Fraction(-2)],
        [Fraction(11), Fraction(-2), Fraction(-7)],
    ]
    while len(starts) < num_starts:
        starts.append([
            Fraction(rng.randint(-50, 50), rng.randint(1, 7)),
            Fraction(rng.randint(-50, 50), rng.randint(1, 7)),
            Fraction(rng.randint(-50, 50), rng.randint(1, 7)),
        ])

    for x0 in starts:
        cur = x0
        for k in range(1, 11):
            cur = jacobi_step(A, b, cur)
            if k >= 3:
                assert cur == y_star, f"Failed 3-step termination for {x0} at step {k}: {cur}"

    # Sample trajectories for tables/figures
    def trace(x0_int: list[int], steps: int = 5) -> list[list[int]]:
        cur = [Fraction(v) for v in x0_int]
        traj = [list(x0_int)]
        for _ in range(steps):
            cur = jacobi_step(A, b, cur)
            traj.append([int(v) for v in cur])
        return traj

    return {
        "rational_starting_points_tested": len(starts),
        "all_hit_yStar_by_step_3": True,
        "all_stationary_for_k_ge_3": True,
        "sample_trajectory_from_zero": trace([0, 0, 0], 5),
        "sample_trajectory_from_5_m3_4": trace([5, -3, 4], 5),
        "sample_trajectory_from_1_1_1": trace([1, 1, 1], 5),
    }


def verify_projected_jacobi_and_lcp(max_k: int = 40, num_nonneg_starts: int = 1000) -> dict:
    A = [[Fraction(v) for v in row] for row in A_INT]
    b = [Fraction(v) for v in B_INT]

    cur = [Fraction(0), Fraction(0), Fraction(0)]
    traj = []
    for k in range(max_k + 1):
        # Verify exact closed form
        if k % 2 == 0:
            m = k // 2
            exp0 = 3 * (2 ** m - 1)
            exp1 = 2 ** (m + 1) - 2
        else:
            m = k // 2
            exp0 = 2 ** (m + 2) - 3
            exp1 = 3 * (2 ** m) - 2
        exp2 = 0
        assert cur == [Fraction(exp0), Fraction(exp1), Fraction(exp2)], f"Closed form mismatch at k={k}: {cur}"
        # Verify Lean inductive linear lower bounds: k <= x0, k <= x1, x2 = 0
        assert cur[0] >= k and cur[1] >= k and cur[2] == 0
        traj.append({"k": k, "x": [int(cur[0]), int(cur[1]), int(cur[2])]})
        cur = proj_jacobi_step(A, b, cur)

    # Verify LCP(-b, A) strict infeasibility identity: (Ax - b)_0 + (Ax - b)_1 = -x_1 - 2 <= -2 < 0
    rng = random.Random(263650)
    nonneg_starts = [
        [Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(10)],
        [Fraction(1), Fraction(2), Fraction(3)],
        [Fraction(100), Fraction(0), Fraction(100)],
        [Fraction(0), Fraction(50), Fraction(25)],
    ]
    while len(nonneg_starts) < num_nonneg_starts:
        nonneg_starts.append([
            Fraction(rng.randint(0, 40), rng.randint(1, 5)),
            Fraction(rng.randint(0, 40), rng.randint(1, 5)),
            Fraction(rng.randint(0, 40), rng.randint(1, 5)),
        ])

    max_sum_w0_w1 = Fraction(-10**9)
    min_k20_norm = Fraction(10**18)
    all_hit_face_x2_zero = True
    max_steps_to_face = 0
    for x0 in nonneg_starts:
        w = [mat_vec(A, x0)[i] - b[i] for i in range(3)]
        assert w[0] + w[1] == -x0[1] - 2
        assert w[0] + w[1] <= -2
        if w[0] + w[1] > max_sum_w0_w1:
            max_sum_w0_w1 = w[0] + w[1]

        cur = x0
        hit_step = None
        for k in range(1, 21):
            cur = proj_jacobi_step(A, b, cur)
            if cur[2] == 0 and hit_step is None:
                hit_step = k
        if hit_step is None:
            all_hit_face_x2_zero = False
        else:
            max_steps_to_face = max(max_steps_to_face, hit_step)
        nrm = max(cur)
        if nrm < min_k20_norm:
            min_k20_norm = nrm
        assert nrm > 1000, f"Unexpectedly small norm at k=20 from {x0}: {cur}"

    # Also test Projected Gauss-Seidel on (A, b) from x^(0) = 0
    pgs_cur = [Fraction(0), Fraction(0), Fraction(0)]
    pgs_traj = []
    for k in range(11):
        pgs_traj.append({"k": k, "x": [int(v) for v in pgs_cur]})
        pgs_cur = proj_gs_step(A, b, pgs_cur)

    # Note: for PGS on (A, b), x_0^{k+1} = max(1 + 2 x_1^k - 2 x_2^k, 0),
    # x_1^{k+1} = max(1 + x_0^{k+1} + 2 x_2^k, 0), x_2^{k+1} = max(-x_0^{k+1} - 2 x_1^{k+1}, 0) = 0!
    # So PGS ALSO diverges exponentially (even faster: x_0^{k+1} = 1 + 2(1 + x_0^k) = 2 x_0^k + 3 -> Theta(2^k))!
    assert all(pt["x"][2] == 0 for pt in pgs_traj)
    assert pgs_traj[10]["x"][0] == 3 * (2 ** 10 - 1) - 2 ** 10 or pgs_traj[10]["x"][0] > 1000

    return {
        "max_k_verified": max_k,
        "closed_form_verified_all_k": True,
        "lean_linear_bounds_verified_all_k": True,
        "first_11_iterates_from_zero": traj[:11],
        "iterate_at_k20": traj[20],
        "iterate_at_k40": traj[40],
        "lcp_infeasibility_identity": "(Ax - b)_0 + (Ax - b)_1 = -x_1 - 2 <= -2 < 0 for all x >= 0",
        "nonneg_starts_tested": len(nonneg_starts),
        "max_w0_plus_w1_observed": str(max_sum_w0_w1),
        "all_starts_enter_x2_eq_0_face": all_hit_face_x2_zero,
        "max_steps_to_enter_x2_eq_0": max_steps_to_face,
        "min_inf_norm_at_k20_over_all_starts": str(min_k20_norm),
        "projected_gs_from_zero_first_11": pgs_traj,
    }


def verify_dimension_minimality_n2(num_trials: int = 500) -> dict:
    """Verify Proposition (Dimension Minimality): for n = 2, rho(J) < 1 implies F^2 is a
    rho(J)^2-contraction in l_infty norm, so Projected Jacobi always converges globally."""
    rng = random.Random(263652)
    max_observed_ratio = 0.0
    max_final_diff = 0.0
    for _ in range(num_trials):
        # Pick alpha, beta with |alpha*beta| < 0.92 (mixed signs allowed!)
        alpha = rng.uniform(-3.0, 3.0)
        if abs(alpha) < 1e-3:
            alpha = 0.5
        max_beta = 0.92 / abs(alpha)
        beta = rng.uniform(-max_beta, max_beta)
        rho_sq = abs(alpha * beta)
        assert rho_sq < 0.93
        c0 = rng.uniform(-5.0, 5.0)
        c1 = rng.uniform(-5.0, 5.0)

        def F(v: tuple[float, float]) -> tuple[float, float]:
            return (max(c0 + alpha * v[1], 0.0), max(c1 + beta * v[0], 0.0))

        x = (rng.uniform(0.0, 10.0), rng.uniform(0.0, 10.0))
        y = (rng.uniform(0.0, 10.0), rng.uniform(0.0, 10.0))
        d0 = max(abs(x[0] - y[0]), abs(x[1] - y[1]))
        if d0 > 1e-9:
            fx2 = F(F(x))
            fy2 = F(F(y))
            d2 = max(abs(fx2[0] - fy2[0]), abs(fx2[1] - fy2[1]))
            assert d2 <= rho_sq * d0 + 1e-12
            if rho_sq > 1e-9:
                max_observed_ratio = max(max_observed_ratio, d2 / (rho_sq * d0))

        # Iterate from both x and y for 600 steps (300 applications of F^2; 0.92^300 < 1.5e-11)
        cur_x, cur_y = x, y
        for _ in range(600):
            cur_x = F(cur_x)
            cur_y = F(cur_y)
        diff_xy = max(abs(cur_x[0] - cur_y[0]), abs(cur_x[1] - cur_y[1]))
        fx_res = max(abs(F(cur_x)[0] - cur_x[0]), abs(F(cur_x)[1] - cur_x[1]))
        max_final_diff = max(max_final_diff, diff_xy, fx_res)
        assert diff_xy < 1e-8 and fx_res < 1e-8

    return {
        "n2_random_systems_tested": num_trials,
        "all_satisfied_F2_contraction_bound": True,
        "max_ratio_d2_over_rho2_d0": round(max_observed_ratio, 6),
        "all_converged_to_unique_fixed_point": True,
        "max_residual_after_600_steps": float(f"{max_final_diff:.3e}"),
    }


def main():
    t0 = time.perf_counter()
    proof_path = sys.argv[1] if len(sys.argv) > 1 else "lean/mo-26365.lean"
    stmt_path = sys.argv[2] if len(sys.argv) > 2 else "lean/OMAStatements/S_mo_26365.lean"
    out_path = sys.argv[3] if len(sys.argv) > 3 else "reports/verification_report.json"

    hygiene = verify_static_hygiene(proof_path, stmt_path)
    alg = verify_matrix_algebra()
    unconstrained = verify_unconstrained_jacobi(1000)
    projected = verify_projected_jacobi_and_lcp(40, 1000)
    dim_min = verify_dimension_minimality_n2(500)
    elapsed = round(time.perf_counter() - t0, 3)

    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": "mo-26365",
        "target_declaration": "OMA.disproof : ¬ (type_of% @OMA.S_mo_26365.main)",
        "proof_sha256": hygiene["proof_sha256"],
        "statement_sha256": hygiene["statement_sha256"],
        "static_hygiene": hygiene,
        "matrix_and_spectral_algebra": alg,
        "unconstrained_jacobi_verification": unconstrained,
        "projected_jacobi_and_lcp_verification": projected,
        "dimension_minimality_n2_verification": dim_min,
        "verification_runtime_seconds": elapsed,
        "overall_status": "PASS",
    }

    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2, ensure_ascii=False)
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
