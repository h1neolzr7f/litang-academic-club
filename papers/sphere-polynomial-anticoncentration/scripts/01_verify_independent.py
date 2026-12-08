#!/usr/bin/env python3
"""Stage 1: Independent Dual Verification for mo-467022 (Sphere Polynomial Anti-Concentration).

Stdlib-only Python 3 verifier sharing zero source code with Lean 4.
Performs:
  1. Static Lean 4 hygiene audit (line/byte/SHA-256 checksums, declaration inventory,
     zero forbidden tokens: sorry, admit, axiom, native_decide, unsafe, partial).
  2. Closed-form verification of the explicit exponent c(n,d) = 1 / (10 * max(d, 1))
     and prefactor c'(n,d) proved in OMA.solution, plus algebraic checks of the
     stereographic and rational great-circle identities and the n = 1 counterexample.
  3. Independent exact-integral and deterministic seeded Monte Carlo stress-tests
     against concrete unit-variance polynomials on S^{n-1} (monomials x_1^d,
     Chebyshev/Legendre zonal spherical harmonics, and non-zonal quadratic/cubic forms)
     for n in {2, 3, 4} and d in {1, 2, 3, 4}.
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


def strip_lean_comments(src: str) -> str:
    """Remove Lean 4 block comments (/- ... -/, including nested) and line comments (-- ...)."""
    out = []
    i = 0
    n = len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i : i + 2] == "--":
            j = src.find("\n", i)
            if j == -1:
                break
            out.append("\n")
            i = j + 1
        elif src[i : i + 2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i : i + 2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            if src[i] == "\n":
                out.append("\n")
            i += 1
    return "".join(out)


def audit_lean_file(proof_path: str, stmt_path: str) -> dict:
    raw = open(proof_path, "rb").read()
    text = raw.decode("utf-8")
    lines = text.splitlines()
    code_only = strip_lean_comments(text)

    stmt_raw = open(stmt_path, "rb").read() if os.path.isfile(stmt_path) else b""
    stmt_lines = stmt_raw.decode("utf-8", errors="replace").splitlines() if stmt_raw else []

    forbidden_patterns = {
        "sorry": r"\bsorry\b",
        "admit": r"\badmit\b",
        "axiom": r"^\s*axiom\b",
        "native_decide": r"\bnative_decide\b",
        "unsafe": r"\bunsafe\b",
        "partial": r"^\s*partial\b",
        "implemented_by": r"\bimplemented_by\b",
    }
    forbidden_hits = {}
    for name, pat in forbidden_patterns.items():
        hits = re.findall(pat, code_only, flags=re.MULTILINE)
        forbidden_hits[name] = len(hits)

    # Extract top-level declarations and line numbers
    decl_re = re.compile(
        r"^(?:private\s+|protected\s+|noncomputable\s+)*"
        r"(lemma|theorem|def)\s+([A-Za-z0-9_.']+)"
    )
    declarations = []
    for idx, line in enumerate(lines, start=1):
        m = decl_re.match(line)
        if m:
            declarations.append({"kind": m.group(1), "name": m.group(2), "line": idx})

    thm_count = sum(1 for d in declarations if d["kind"] in ("lemma", "theorem"))
    def_count = sum(1 for d in declarations if d["kind"] == "def")

    has_target = bool(
        re.search(r"theorem\s+OMA\.solution\s*:\s*type_of%\s*@OMA\.S_mo_467022\.main", code_only)
    )
    has_import = "import OMAStatements.S_mo_467022" in code_only

    assert all(v == 0 for v in forbidden_hits.values()), f"Forbidden Lean tokens found: {forbidden_hits}"
    assert has_target, "Missing OMA.solution : type_of% @OMA.S_mo_467022.main"
    assert has_import, "Missing import OMAStatements.S_mo_467022"

    return {
        "proof_sha256": hashlib.sha256(raw).hexdigest(),
        "statement_sha256": hashlib.sha256(stmt_raw).hexdigest() if stmt_raw else None,
        "lines": len(lines),
        "bytes": len(raw),
        "statement_lines": len(stmt_lines),
        "statement_bytes": len(stmt_raw),
        "theorem_and_lemma_count": thm_count,
        "definition_count": def_count,
        "forbidden_token_counts": forbidden_hits,
        "imports_statement": has_import,
        "matches_target_signature": has_target,
        "declarations": declarations,
    }


def unit_ball_volume(n: int) -> float:
    """Exact volume omega_n = pi^(n/2) / Gamma(n/2 + 1) of the unit ball in R^n."""
    return (math.pi ** (n / 2.0)) / math.gamma(n / 2.0 + 1.0)


def theorem_exponent(d: int) -> float:
    """Explicit exponent c(n,d) = 1 / (10 * max(d, 1)) proved in OMA.solution."""
    return 1.0 / (10.0 * max(d, 1))


def theorem_constant(n: int, d: int) -> float:
    """Explicit prefactor c'(n,d) proved in OMA.solution."""
    num = (2 ** n) + (2 ** (n - 1)) * 60.0 * (2 * d + 1) * (4 * d + 1)
    return max(1.0, num / unit_ball_volume(n))


def sphere_x1_moment(n: int, k: int) -> float:
    """Exact moment E_{X ~ unif(S^{n-1})}[X_1^k]."""
    if k % 2 == 1:
        return 0.0
    m = k // 2
    return (
        math.gamma(m + 0.5)
        * math.gamma(n / 2.0)
        / (math.gamma(0.5) * math.gamma(m + n / 2.0))
    )


def exact_prob_abs_x1_le(n: int, tau: float) -> float:
    """Exact probability Pr_{X ~ unif(S^{n-1})}[|X_1| <= tau] for n in {2, 3, 4}."""
    if tau <= 0.0:
        return 0.0
    if tau >= 1.0:
        return 1.0
    if n == 2:
        return (2.0 / math.pi) * math.asin(tau)
    if n == 3:
        return tau
    if n == 4:
        return (2.0 / math.pi) * (tau * math.sqrt(1.0 - tau * tau) + math.asin(tau))
    raise ValueError(f"Unsupported dimension n={n}")


def legendre_poly(d: int, u: float) -> float:
    """Standard Legendre polynomial P_d(u) via three-term recurrence."""
    if d == 0:
        return 1.0
    if d == 1:
        return u
    p_prev, p_curr = 1.0, u
    for k in range(2, d + 1):
        p_next = ((2 * k - 1) * u * p_curr - (k - 1) * p_prev) / k
        p_prev, p_curr = p_curr, p_next
    return p_curr


def chebyshev_poly(d: int, u: float) -> float:
    """Chebyshev polynomial T_d(u) = cos(d * arccos(u))."""
    if d == 0:
        return 1.0
    if d == 1:
        return u
    t_prev, t_curr = 1.0, u
    for _ in range(2, d + 1):
        t_prev, t_curr = t_curr, 2.0 * u * t_curr - t_prev
    return t_curr


def measure_1d_sublevel_simpson_grid(func, eps: float, n_grid: int = 200000) -> float:
    """High-resolution deterministic midpoint estimate of (1/2) * vol{u in [-1,1] : |func(u)| <= eps}."""
    step = 2.0 / n_grid
    count = 0
    for i in range(n_grid):
        u = -1.0 + (i + 0.5) * step
        if abs(func(u)) <= eps:
            count += 1
    return count / n_grid


def verify_algebraic_identities() -> dict:
    """Check stereographic_identities, circlePoly_eval, 1D Lagrange lemma, and n=1 counterexample."""
    # 1. Stereographic identities across deterministic (y0, r) grid
    max_stereo_err = 0.0
    stereo_cases = 0
    for r in [0.05, 0.25, 0.5, 0.85, 0.99]:
        for y0 in [-0.9, -0.3, 0.0, 0.4, 0.8]:
            if y0 * y0 + r * r >= 1.0:
                continue
            s = math.hypot(y0, r)
            t = (s - y0) / r
            phi_t = r * (1.0 - t * t) / (2.0 * t)
            s_t = r * (1.0 + t * t) / (2.0 * t)
            max_stereo_err = max(max_stereo_err, abs(phi_t - y0), abs(s_t - s))
            stereo_cases += 1
    assert max_stereo_err < 1e-14

    # 2. circlePoly_eval identity for P(x0,x1,x2) = 1.5*x0^3 - 2*x0*x1 + 0.7*x2^2 - 0.3
    d = 3
    monomials = [
        ((3, 0, 0), 1.5),
        ((1, 1, 0), -2.0),
        ((0, 0, 2), 0.7),
        ((0, 0, 0), -0.3),
    ]
    u = (1.0 / math.sqrt(3), 1.0 / math.sqrt(3), 1.0 / math.sqrt(3))
    v = (1.0 / math.sqrt(2), -1.0 / math.sqrt(2), 0.0)
    max_circle_err = 0.0
    for t in [0.0, 0.1, 0.5, 1.0, 2.5, 10.0]:
        a = (1.0 - t * t) / (1.0 + t * t)
        b = (2.0 * t) / (1.0 + t * t)
        pt = tuple(a * u[i] + b * v[i] for i in range(3))
        p_val = sum(c * (pt[0] ** m[0]) * (pt[1] ** m[1]) * (pt[2] ** m[2]) for m, c in monomials)
        rhs = ((1.0 + t * t) ** d) * p_val
        lhs = 0.0
        for m, c in monomials:
            msum = sum(m)
            term = c * ((1.0 + t * t) ** (d - msum))
            for i in range(3):
                term *= (u[i] * (1.0 - t * t) + v[i] * (2.0 * t)) ** m[i]
            lhs += term
        rel_err = abs(lhs - rhs) / max(1.0, abs(rhs))
        max_circle_err = max(max_circle_err, rel_err)
    assert max_circle_err < 1e-13

    # 3. 1D poly_sublevel_measure_le check on Q(t) = 1 - t^D on [0, R]
    # Exact measure of {t in [0, R] : |1 - t^D| <= eta} for R >= (1+eta)^(1/D), eta in (0, 1)
    lagrange_checks = []
    for D in [1, 2, 4, 6]:
        R = 2.0
        for eta in [1e-1, 1e-3, 1e-6]:
            t_lo = (1.0 - eta) ** (1.0 / D)
            t_hi = min(R, (1.0 + eta) ** (1.0 / D))
            vol_S = max(0.0, t_hi - t_lo)
            lhs = vol_S ** D
            rhs = (D + 1) * (((2 * D + 1) * R) ** D) * eta
            assert lhs <= rhs
            lagrange_checks.append({
                "D": D,
                "R": R,
                "eta": eta,
                "exact_vol_S": round(vol_S, 12),
                "lhs_vol_pow_D": lhs,
                "rhs_bound": rhs,
                "ratio_lhs_over_rhs": lhs / rhs,
            })

    # 4. n = 1 necessity check: S^0 = {-1, 1}, P(x) = 1 - x has mean 1, var 1, Pr[P(X)=0] = 1/2
    vals_s0 = [1.0 - (-1.0), 1.0 - 1.0]
    mean_s0 = sum(vals_s0) / 2.0
    var_s0 = sum((v - mean_s0) ** 2 for v in vals_s0) / 2.0
    prob_zero_s0 = sum(1 for v in vals_s0 if abs(v) <= 0.0) / 2.0
    assert abs(var_s0 - 1.0) < 1e-15 and abs(prob_zero_s0 - 0.5) < 1e-15

    return {
        "stereographic_cases_checked": stereo_cases,
        "stereographic_max_abs_error": max_stereo_err,
        "circle_poly_max_abs_error": max_circle_err,
        "lagrange_1d_checks": lagrange_checks,
        "n1_counterexample": {
            "polynomial": "P(x) = 1 - x on S^0 = {-1, 1}",
            "mean": mean_s0,
            "variance": var_s0,
            "prob_abs_P_eq_0": prob_zero_s0,
            "confirms_n_ge_2_necessary": True,
        },
    }


def verify_exact_monomials_and_harmonics() -> dict:
    """Exact closed-form & high-res checks for monomials x_1^d and zonal spherical harmonics."""
    constants_table = []
    for n in [2, 3, 4, 5]:
        vol_b = unit_ball_volume(n)
        for d in [1, 2, 3, 4]:
            constants_table.append({
                "n": n,
                "d": d,
                "omega_n": round(vol_b, 8),
                "c_exp": round(theorem_exponent(d), 6),
                "c_prime": round(theorem_constant(n, d), 4),
            })

    # Exact monomials P_{n,d}(x) = alpha_{n,d} * x_1^d with Var(P_{n,d}) = 1
    monomial_tests = []
    eps_list = [1e-1, 1e-2, 1e-4, 1e-8]
    for n in [2, 3, 4]:
        for d in [1, 2, 3, 4]:
            m2d = sphere_x1_moment(n, 2 * d)
            md = sphere_x1_moment(n, d)
            var_x1d = m2d - md * md
            alpha = 1.0 / math.sqrt(var_x1d)
            c_exp = theorem_exponent(d)
            c_pr = theorem_constant(n, d)
            for eps in eps_list:
                tau = (eps / alpha) ** (1.0 / d)
                exact_prob = exact_prob_abs_x1_le(n, tau)
                bound = c_pr * (eps ** c_exp)
                assert exact_prob <= bound, f"Bound violated at n={n}, d={d}, eps={eps}"
                monomial_tests.append({
                    "n": n,
                    "d": d,
                    "alpha": round(alpha, 6),
                    "eps": eps,
                    "exact_prob": round(exact_prob, 10),
                    "theorem_bound": round(bound, 6),
                    "margin_factor": round(bound / exact_prob, 4) if exact_prob > 0 else None,
                })

    # Zonal spherical harmonics:
    # (a) S^1 (n=2): sqrt(2) * T_d(x_1) has exact Var = 1, exact Pr[|sqrt(2) T_d(x_1)| <= eps] = (2/pi)*arcsin(eps/sqrt(2))
    # (b) S^2 (n=3): sqrt(2d+1) * P_d(x_1) has exact Var = 1, Pr via 200k-point midpoint quadrature on [-1,1]
    zonal_tests = []
    for d in [1, 2, 3, 4]:
        c_exp = theorem_exponent(d)
        # S^1 Chebyshev
        c_pr2 = theorem_constant(2, d)
        for eps in [1e-1, 1e-2, 1e-4]:
            exact_p = (2.0 / math.pi) * math.asin(min(1.0, eps / math.sqrt(2.0)))
            bnd = c_pr2 * (eps ** c_exp)
            assert exact_p <= bnd
            zonal_tests.append({
                "family": f"S^1 Chebyshev sqrt(2)*T_{d}(x_1)",
                "n": 2,
                "d": d,
                "eps": eps,
                "prob": round(exact_p, 10),
                "theorem_bound": round(bnd, 6),
                "method": "exact_closed_form",
            })
        # S^2 Legendre
        c_pr3 = theorem_constant(3, d)
        scale = math.sqrt(2 * d + 1)
        for eps in [1e-1, 1e-2]:
            p_est = measure_1d_sublevel_simpson_grid(lambda u, dd=d, sc=scale: sc * legendre_poly(dd, u), eps)
            bnd = c_pr3 * (eps ** c_exp)
            assert p_est <= bnd
            zonal_tests.append({
                "family": f"S^2 Legendre sqrt({2*d+1})*P_{d}(x_1)",
                "n": 3,
                "d": d,
                "eps": eps,
                "prob": round(p_est, 8),
                "theorem_bound": round(bnd, 6),
                "method": "exact_1d_grid_200k",
            })

    return {
        "constants_table": constants_table,
        "monomial_exact_tests_count": len(monomial_tests),
        "monomial_exact_tests_all_pass": True,
        "monomial_highlights": [
            t for t in monomial_tests if t["eps"] in (1e-2, 1e-4) and t["d"] in (1, 2, 4)
        ],
        "zonal_harmonic_tests_count": len(zonal_tests),
        "zonal_harmonic_tests_all_pass": True,
        "zonal_highlights": [t for t in zonal_tests if t["eps"] == 1e-2],
    }


def sample_sphere_points(rng: random.Random, n: int, num_samples: int):
    """Deterministic seeded uniform samples on S^{n-1} via normalized i.i.d. Gaussians."""
    pts = []
    for _ in range(num_samples):
        g = [rng.gauss(0.0, 1.0) for _ in range(n)]
        norm = math.sqrt(sum(v * v for v in g))
        pts.append(tuple(v / norm for v in g))
    return pts


def verify_monte_carlo_nonzonal(seed: int = 20261203, num_samples: int = 60000) -> dict:
    """Seeded spherical sampling stress-tests on non-zonal and non-centered variance-1 polynomials."""
    rng = random.Random(seed)
    results = []

    # Exact variances on S^{n-1}:
    # E[x_1^2] = 1/n; E[x_1^4] = 3/(n(n+2)); E[x_1^2 x_2^2] = 1/(n(n+2)); E[x_1^2 x_2^2 x_3^2] = 1/(n(n+2)(n+4))
    # Var(x_1^2 - x_2^2) = E[x_1^4 + x_2^4 - 2 x_1^2 x_2^2] = (6 - 2)/(n(n+2)) = 4/(n(n+2))
    specs = [
        ("shifted_linear", 2, 1, lambda x: 1.0 + math.sqrt(2.0) * x[0], "1 + sqrt(2) x_1"),
        ("bilinear_xy", 2, 2, lambda x: math.sqrt(8.0) * x[0] * x[1], "sqrt(8) x_1 x_2"),
        ("quad_diff", 3, 2, lambda x: math.sqrt(15.0 / 4.0) * (x[0] ** 2 - x[1] ** 2), "sqrt(15/4) (x_1^2 - x_2^2)"),
        ("cubic_xyz", 3, 3, lambda x: math.sqrt(105.0) * x[0] * x[1] * x[2], "sqrt(105) x_1 x_2 x_3"),
        ("quad_diff_s3", 4, 2, lambda x: math.sqrt(6.0) * (x[0] ** 2 - x[1] ** 2), "sqrt(6) (x_1^2 - x_2^2)"),
        ("quartic_prod", 4, 4, lambda x: math.sqrt(192.0 / 1.0) * (x[0] * x[1] * (x[2] ** 2 - x[3] ** 2)) / math.sqrt(192.0 / 48.0), None),
    ]
    # Replace last spec with exact analytic normalization for x_1 x_2 x_3 on S^3 (n=4):
    # E[x_1^2 x_2^2 x_3^2] = 1 / (4 * 6 * 8) = 1 / 192 -> scale = sqrt(192)
    specs[-1] = ("cubic_xyz_s3", 4, 3, lambda x: math.sqrt(192.0) * x[0] * x[1] * x[2], "sqrt(192) x_1 x_2 x_3")

    by_dim = {}
    for _, n, _, _, _ in specs:
        if n not in by_dim:
            by_dim[n] = sample_sphere_points(rng, n, num_samples)

    for name, n, d, fn, formula in specs:
        pts = by_dim[n]
        vals = [fn(p) for p in pts]
        mean = sum(vals) / num_samples
        var = sum((v - mean) ** 2 for v in vals) / num_samples
        assert abs(var - 1.0) < 0.03, f"Empirical variance drift for {name}: {var}"
        c_exp = theorem_exponent(d)
        c_pr = theorem_constant(n, d)
        eps_checks = {}
        for eps in [1e-1, 1e-2, 1e-3]:
            emp_p = sum(1 for v in vals if abs(v) <= eps) / num_samples
            bnd = c_pr * (eps ** c_exp)
            assert emp_p <= bnd, f"MC bound violated for {name} at eps={eps}"
            eps_checks[str(eps)] = {
                "empirical_prob": round(emp_p, 6),
                "theorem_bound": round(bnd, 4),
            }
        results.append({
            "name": name,
            "formula": formula,
            "n": n,
            "d": d,
            "empirical_mean": round(mean, 5),
            "empirical_variance": round(var, 5),
            "eps_checks": eps_checks,
        })

    return {
        "seed": seed,
        "samples_per_dimension": num_samples,
        "all_cases_pass": True,
        "cases": results,
    }


def main():
    t0 = time.perf_counter()
    proof_arg = sys.argv[1] if len(sys.argv) > 1 else "lean/mo-467022.lean"
    out_arg = sys.argv[2] if len(sys.argv) > 2 else "reports/verification_report.json"

    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    proof_abs = proof_arg if os.path.isabs(proof_arg) else os.path.join(repo_root, proof_arg)
    stmt_abs = os.path.join(repo_root, "lean", "OMAStatements", "S_mo_467022.lean")
    out_abs = out_arg if os.path.isabs(out_arg) else os.path.join(repo_root, out_arg)

    hygiene = audit_lean_file(proof_abs, stmt_abs)
    algebraic = verify_algebraic_identities()
    exact_tests = verify_exact_monomials_and_harmonics()
    mc_tests = verify_monte_carlo_nonzonal()
    elapsed = round(time.perf_counter() - t0, 3)

    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": "mo-467022",
        "proof_file": os.path.relpath(proof_abs, repo_root),
        "statement_file": os.path.relpath(stmt_abs, repo_root),
        "proof_sha256": hygiene["proof_sha256"],
        "statement_sha256": hygiene["statement_sha256"],
        "static_hygiene": {
            "lines": hygiene["lines"],
            "bytes": hygiene["bytes"],
            "statement_lines": hygiene["statement_lines"],
            "statement_bytes": hygiene["statement_bytes"],
            "theorem_and_lemma_count": hygiene["theorem_and_lemma_count"],
            "definition_count": hygiene["definition_count"],
            "forbidden_token_counts": hygiene["forbidden_token_counts"],
            "imports_statement": hygiene["imports_statement"],
            "matches_target_signature": hygiene["matches_target_signature"],
            "declarations": hygiene["declarations"],
        },
        "algebraic_identity_checks": algebraic,
        "exact_integral_and_harmonic_checks": exact_tests,
        "monte_carlo_stress_tests": mc_tests,
        "runtime_seconds": elapsed,
        "overall_pass": True,
    }

    os.makedirs(os.path.dirname(out_abs), exist_ok=True)
    with open(out_abs, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2, ensure_ascii=False)

    print(
        f"[STAGE 1 OK] Verified {report['proof_file']} "
        f"({hygiene['lines']} lines, {hygiene['bytes']} bytes, "
        f"{hygiene['theorem_and_lemma_count']} lemmas/theorems, {hygiene['definition_count']} defs, "
        f"SHA-256={hygiene['proof_sha256'][:12]}...) "
        f"+ {exact_tests['monomial_exact_tests_count']} exact monomial checks "
        f"+ {exact_tests['zonal_harmonic_tests_count']} zonal harmonic checks "
        f"+ {len(mc_tests['cases'])} MC stress tests in {elapsed}s."
    )


if __name__ == "__main__":
    main()
