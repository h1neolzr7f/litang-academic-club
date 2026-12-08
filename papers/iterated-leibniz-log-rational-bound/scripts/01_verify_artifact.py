#!/usr/bin/env python3
"""Stage 1: Independent High-Precision Python Verifier for mo-331407.

Uses ONLY the Python 3 standard library (decimal.Decimal at 60-digit precision,
math, hashlib, json, re) with zero code shared with Lean 4 or Mathlib.

Independently verifies:
  1. Static Lean 4 proof & statement hygiene (SHA-256 digests, line/byte/declaration
     counts, zero forbidden tokens, exact OMA.solution interface signature).
  2. Exact n-th derivatives iteratedDeriv n (f n t) u via truncated Taylor-series
     (jet) arithmetic of order n around v = u + eps, completely independent of
     Leibniz's rule, cross-checked against:
       (a) Lean's factor derivative formulas pTerm, logTerm, denTerm;
       (b) Lean's two-stage Leibniz expansion (hstep1);
       (c) The exact harmonic-number inner-sum identity
           (p*g)^(i)(u) = (-1)^i * (n)_i * (1-u)^(n-i) * (ln(1-u) + H_n - H_{n-i});
       (d) The exact sign law sgn(T_n(i, j; t, u)) = (-1)^(j+1) for all 0 <= j <= i <= n.
  3. The main inequality |iteratedDeriv n (f n t) u| <= bound n t u and tightness
     ratios across a dense 539-point grid:
       n in {2, ..., 12}, t in {0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 0.95},
       u in {0.05, 0.1, 0.25, 0.5, 0.75, 0.9, 0.95}.
  4. Quantitative 4-way comparison of exact |f^(n)(u)|, Lean's certified two-stage
     Leibniz bound (bound), the single-stage harmonic-collapsed Leibniz bound (bound_H),
     and the optimized Cauchy integral circle bound B_Cauchy*(n, t, u).
"""
from decimal import Decimal, getcontext
import hashlib
import json
import math
import os
import re
import sys
import time

# 60 decimal digits eliminates catastrophic cancellation even at n = 12
getcontext().prec = 60

FORBIDDEN_TOKENS = [
    "sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern"
]


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.DOTALL)
    src = re.sub(r"--[^\n]*", "", src)
    return src


def audit_static_hygiene(proof_path: str, stmt_path: str) -> dict:
    proof_bytes = open(proof_path, "rb").read()
    stmt_bytes = open(stmt_path, "rb").read()
    proof_src = proof_bytes.decode("utf-8")
    stmt_src = stmt_bytes.decode("utf-8")

    clean_proof = strip_lean_comments(proof_src)
    forbidden_hits = {}
    for tok in FORBIDDEN_TOKENS:
        matches = re.findall(rf"\b{re.escape(tok)}\b", clean_proof)
        if matches:
            forbidden_hits[tok] = len(matches)

    thm_lemma_pat = re.compile(
        r"^(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_.']+)",
        re.MULTILINE,
    )
    def_pat = re.compile(
        r"^(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:def|abbrev|structure|inductive)\s+([A-Za-z0-9_.']+)",
        re.MULTILINE,
    )
    inst_pat = re.compile(r"^(?:private\s+|local\s+)?instance\b", re.MULTILINE)

    proof_thms = thm_lemma_pat.findall(clean_proof)
    proof_defs = def_pat.findall(clean_proof)
    proof_insts = inst_pat.findall(clean_proof)

    clean_stmt = strip_lean_comments(stmt_src)
    stmt_thms = thm_lemma_pat.findall(clean_stmt)
    stmt_defs = def_pat.findall(clean_stmt)

    has_exact_iface = bool(
        re.search(r"theorem\s+OMA\.solution\s*:\s*type_of%\s*@OMA\.S_mo_331407\.main\b", clean_proof)
    )
    has_import = "import OMAStatements.S_mo_331407" in clean_proof

    assert len(forbidden_hits) == 0, f"Forbidden tokens found: {forbidden_hits}"
    assert has_exact_iface, "Missing exact OMA.solution interface!"
    assert has_import, "Missing OMAStatements.S_mo_331407 import!"

    return {
        "proof_lines": len(proof_src.splitlines()),
        "proof_bytes": len(proof_bytes),
        "statement_lines": len(stmt_src.splitlines()),
        "statement_bytes": len(stmt_bytes),
        "theorem_and_lemma_count": len(proof_thms),
        "theorem_and_lemma_names": proof_thms,
        "definition_and_structure_count": len(proof_defs),
        "definition_and_structure_names": proof_defs,
        "instance_count": len(proof_insts),
        "statement_theorem_count": len(stmt_thms),
        "statement_definition_count": len(stmt_defs),
        "statement_definition_names": stmt_defs,
        "forbidden_tokens_found": forbidden_hits,
        "exact_oma_solution_interface": has_exact_iface,
        "imports_statement_module": has_import,
    }


# ---------- High-Precision Truncated Taylor Series (Jet) Arithmetic ----------

def jet_mul(a: list[Decimal], b: list[Decimal], deg: int) -> list[Decimal]:
    out = [Decimal(0)] * (deg + 1)
    for i in range(deg + 1):
        ai = a[i]
        if ai == 0:
            continue
        for j in range(deg + 1 - i):
            out[i + j] += ai * b[j]
    return out


def jet_pow(base: list[Decimal], exp: int, deg: int) -> list[Decimal]:
    res = [Decimal(0)] * (deg + 1)
    res[0] = Decimal(1)
    cur = base[:]
    e = exp
    while e > 0:
        if e & 1:
            res = jet_mul(res, cur, deg)
        e >>= 1
        if e > 0:
            cur = jet_mul(cur, cur, deg)
    return res


def jet_inv(a: list[Decimal], deg: int) -> list[Decimal]:
    """Series reciprocal b such that a * b = 1 mod eps^(deg+1)."""
    inv0 = Decimal(1) / a[0]
    b = [Decimal(0)] * (deg + 1)
    b[0] = inv0
    for k in range(1, deg + 1):
        s = Decimal(0)
        for j in range(1, k + 1):
            s += a[j] * b[k - j]
        b[k] = -s * inv0
    return b


def jet_exp(a: list[Decimal], deg: int) -> list[Decimal]:
    """Series exponential exp(a) via ODE (exp(a))' = a' * exp(a)."""
    out = [Decimal(0)] * (deg + 1)
    out[0] = a[0].exp()
    for k in range(1, deg + 1):
        s = Decimal(0)
        for j in range(1, k + 1):
            s += Decimal(j) * a[j] * out[k - j]
        out[k] = s / Decimal(k)
    return out


def jet_p(n: int, u: Decimal, deg: int) -> list[Decimal]:
    lin = [Decimal(0)] * (deg + 1)
    lin[0] = Decimal(1) - u
    if deg >= 1:
        lin[1] = Decimal(-1)
    return jet_pow(lin, n, deg)


def jet_log(u: Decimal, deg: int) -> list[Decimal]:
    """Taylor jet of ln(1 - (u + eps)) = ln(a) - sum_{k>=1} eps^k / (k * a^k), a = 1 - u."""
    a = Decimal(1) - u
    out = [Decimal(0)] * (deg + 1)
    out[0] = a.ln()
    inv_a = Decimal(1) / a
    pow_inv_a = Decimal(1)
    for k in range(1, deg + 1):
        pow_inv_a *= inv_a
        out[k] = -pow_inv_a / Decimal(k)
    return out


def jet_den_inv(n: int, t: Decimal, u: Decimal, deg: int) -> list[Decimal]:
    lin = [Decimal(0)] * (deg + 1)
    lin[0] = Decimal(1) - u * t
    if deg >= 1:
        lin[1] = -t
    denom = jet_pow(lin, n + 1, deg)
    return jet_inv(denom, deg)


# ---------- Exact Lean Statement Formulas ----------

def desc_factorial(n: int, k: int) -> int:
    prod = 1
    for j in range(k):
        prod *= (n - j)
    return prod


def p_term(n: int, k: int, u: Decimal) -> Decimal:
    sign = Decimal(-1) if (k % 2 == 1) else Decimal(1)
    return sign * Decimal(desc_factorial(n, k)) * ((Decimal(1) - u) ** (n - k))


def log_term(k: int, u: Decimal) -> Decimal:
    if k == 0:
        return (Decimal(1) - u).ln()
    m = k - 1
    s1 = Decimal(-1) if ((m + 1) % 2 == 1) else Decimal(1)
    s2 = Decimal(-1) if (m % 2 == 1) else Decimal(1)
    return s1 * (s2 * Decimal(math.factorial(m)) * ((Decimal(1) - u) ** (-1 - m)))


def den_term(n: int, k: int, t: Decimal, u: Decimal) -> Decimal:
    sign = Decimal(-1) if (k % 2 == 1) else Decimal(1)
    prod = Decimal(1)
    for j in range(k):
        prod *= Decimal(-(n + 1) - j)
    return (t ** k) * (sign * (prod * ((Decimal(1) - u * t) ** (-(n + 1) - k))))


def harmonic(m: int) -> Decimal:
    s = Decimal(0)
    for r in range(1, m + 1):
        s += Decimal(1) / Decimal(r)
    return s


def leibniz_signed_and_bound(n: int, t: Decimal, u: Decimal) -> tuple[Decimal, Decimal, Decimal, bool]:
    """Returns (signed_sum, two_stage_bound, harmonic_single_stage_bound, sign_law_ok)."""
    signed_total = Decimal(0)
    bound_total = Decimal(0)
    bound_h_total = Decimal(0)
    sign_law_ok = True

    h_n = harmonic(n)
    one_minus_u = Decimal(1) - u
    ln_1mu = one_minus_u.ln()

    for i in range(n + 1):
        c_ni = Decimal(math.comb(n, i))
        dt = den_term(n, n - i, t, u)
        inner_signed = Decimal(0)
        for j in range(i + 1):
            c_ij = Decimal(math.comb(i, j))
            term = c_ni * (c_ij * p_term(n, j, u) * log_term(i - j, u)) * dt
            expected_neg = ((j + 1) % 2 == 1)
            if expected_neg and not (term < 0):
                sign_law_ok = False
            if (not expected_neg) and not (term > 0):
                sign_law_ok = False
            inner_signed += term
            bound_total += abs(term)
        signed_total += inner_signed

        # Exact harmonic inner-sum identity check:
        # (p*g)^(i)(u) = (-1)^i * (n)_i * (1-u)^(n-i) * (ln(1-u) + H_n - H_{n-i})
        sign_i = Decimal(-1) if (i % 2 == 1) else Decimal(1)
        pg_i = sign_i * Decimal(desc_factorial(n, i)) * (one_minus_u ** (n - i)) * (
            ln_1mu + h_n - harmonic(n - i)
        )
        expected_inner = c_ni * pg_i * dt
        scale = max(abs(inner_signed), abs(expected_inner), Decimal(1))
        assert abs(inner_signed - expected_inner) / scale < Decimal("1e-50"), (
            f"Harmonic identity mismatch at n={n}, t={t}, u={u}, i={i}"
        )
        bound_h_total += abs(expected_inner)

    return signed_total, bound_total, bound_h_total, sign_law_ok


def cauchy_circle_bound_opt(n: int, t_f: float, u_f: float) -> tuple[float, float]:
    """Optimized explicit Cauchy circle bound over r in (0, 1 - u).

    On |z - u| = r < 1 - u (valid because pole 1/t satisfies 1/t - u > 1 - u):
      |1 - z| <= 1 - u + r,
      |ln(1 - z)| <= sqrt(max(|ln(1-u-r)|, |ln(1-u+r)|)^2 + arcsin(r/(1-u))^2),
      |1 - z*t| >= 1 - (u + r)*t > 0.
    Returns (best_bound, best_alpha) where r = alpha * (1 - u).
    """
    best = float("inf")
    best_alpha = 0.5
    fact_n = math.factorial(n)
    one_minus_u = 1.0 - u_f
    # Coarse + refined golden-like scan on alpha = r / (1 - u) in [0.005, 0.995]
    def eval_alpha(alpha: float) -> float:
        r = alpha * one_minus_u
        log_mag = math.hypot(
            max(abs(math.log(one_minus_u - r)), abs(math.log(one_minus_u + r))),
            math.asin(alpha),
        )
        num = fact_n * ((one_minus_u + r) ** n) * log_mag
        den = (r ** n) * ((1.0 - (u_f + r) * t_f) ** (n + 1))
        return num / den

    for k in range(1, 200):
        alpha = k / 200.0
        val = eval_alpha(alpha)
        if val < best:
            best = val
            best_alpha = alpha

    lo = max(1e-4, best_alpha - 0.01)
    hi = min(1.0 - 1e-4, best_alpha + 0.01)
    for _ in range(40):
        m1 = lo + (hi - lo) / 3.0
        m2 = hi - (hi - lo) / 3.0
        v1, v2 = eval_alpha(m1), eval_alpha(m2)
        if v1 < v2:
            hi = m2
            if v1 < best:
                best, best_alpha = v1, m1
        else:
            lo = m1
            if v2 < best:
                best, best_alpha = v2, m2
    return best, best_alpha


def main():
    if len(sys.argv) != 4:
        print(f"Usage: {sys.argv[0]} <proof.lean> <statement.lean> <out.json>", file=sys.stderr)
        sys.exit(2)

    t0 = time.perf_counter()
    proof_path, stmt_path, out_path = sys.argv[1], sys.argv[2], sys.argv[3]

    hygiene = audit_static_hygiene(proof_path, stmt_path)
    proof_sha = sha256_file(proof_path)
    stmt_sha = sha256_file(stmt_path)

    ns = list(range(2, 13))
    ts = ["0.05", "0.1", "0.25", "0.5", "0.75", "0.9", "0.95"]
    us = ["0.05", "0.1", "0.25", "0.5", "0.75", "0.9", "0.95"]

    max_factor_rel_err = Decimal(0)
    max_leibniz_rel_err = Decimal(0)
    max_exp_log_err = Decimal(0)
    total_grid_points = 0
    total_double_sum_terms = 0
    all_inequalities_hold = True
    all_sign_laws_hold = True
    all_cauchy_hold = True
    cauchy_beats_leibniz_count = 0
    harmonic_beats_cauchy_count = 0

    per_n_summary = []
    global_max_rho = (-1.0, None)
    global_min_rho = (2.0, None)
    benchmark_samples = []

    benchmark_coords = [
        (2, "0.5", "0.5"),
        (3, "0.5", "0.5"),
        (4, "0.5", "0.5"),
        (5, "0.5", "0.5"),
        (6, "0.5", "0.5"),
        (8, "0.5", "0.5"),
        (10, "0.5", "0.5"),
        (12, "0.5", "0.5"),
        (2, "0.95", "0.05"),
        (6, "0.9", "0.9"),
        (8, "0.1", "0.9"),
        (10, "0.9", "0.1"),
    ]
    benchmark_set = set(benchmark_coords)

    for n in ns:
        fact_n = Decimal(math.factorial(n))
        rhos_n = []
        rhos_h_n = []
        cauchy_over_leibniz_n = []
        for ts_str in ts:
            t_dec = Decimal(ts_str)
            t_f = float(ts_str)
            for us_str in us:
                u_dec = Decimal(us_str)
                u_f = float(us_str)
                total_grid_points += 1
                total_double_sum_terms += (n + 1) * (n + 2) // 2

                # 1. Independent Taylor-series jet calculation
                jp = jet_p(n, u_dec, n)
                jg = jet_log(u_dec, n)
                jh = jet_den_inv(n, t_dec, u_dec, n)

                # Sanity-check exp(jet_log) == (1 - u) - eps
                exp_jg = jet_exp(jg, n)
                expected_lin = [Decimal(1) - u_dec, Decimal(-1)] + [Decimal(0)] * (n - 1)
                for k in range(n + 1):
                    err = abs(exp_jg[k] - expected_lin[k])
                    if err > max_exp_log_err:
                        max_exp_log_err = err

                # Cross-check individual factor derivatives against pTerm, logTerm, denTerm
                for k in range(n + 1):
                    fk = Decimal(math.factorial(k))
                    for jet_val, formula_val in (
                        (fk * jp[k], p_term(n, k, u_dec)),
                        (fk * jg[k], log_term(k, u_dec)),
                        (fk * jh[k], den_term(n, k, t_dec, u_dec)),
                    ):
                        denom = max(abs(jet_val), abs(formula_val), Decimal(1))
                        rel = abs(jet_val - formula_val) / denom
                        if rel > max_factor_rel_err:
                            max_factor_rel_err = rel

                # Exact n-th derivative of f = (p * g) * h via pure jet Cauchy product
                jf = jet_mul(jet_mul(jp, jg, n), jh, n)
                exact_deriv_n = fact_n * jf[n]

                # 2. Signed Leibniz sum, Lean two-stage bound, harmonic single-stage bound
                signed_sum, bound_val, bound_h_val, sign_ok = leibniz_signed_and_bound(n, t_dec, u_dec)
                if not sign_ok:
                    all_sign_laws_hold = False

                scale = max(abs(exact_deriv_n), abs(signed_sum), Decimal(1))
                rel_leib = abs(exact_deriv_n - signed_sum) / scale
                if rel_leib > max_leibniz_rel_err:
                    max_leibniz_rel_err = rel_leib

                abs_exact = abs(exact_deriv_n)
                if not (abs_exact <= bound_val and abs_exact <= bound_h_val and bound_h_val <= bound_val):
                    all_inequalities_hold = False

                rho = float(abs_exact / bound_val)
                rho_h = float(abs_exact / bound_h_val)
                rhos_n.append(rho)
                rhos_h_n.append(rho_h)

                if rho > global_max_rho[0]:
                    global_max_rho = (rho, {"n": n, "t": t_f, "u": u_f})
                if rho < global_min_rho[0]:
                    global_min_rho = (rho, {"n": n, "t": t_f, "u": u_f})

                # 3. Optimized Cauchy circle bound comparison
                c_bound, c_alpha = cauchy_circle_bound_opt(n, t_f, u_f)
                abs_exact_f = float(abs_exact)
                bound_f = float(bound_val)
                bound_h_f = float(bound_h_val)
                if abs_exact_f > c_bound * (1.0 + 1e-12):
                    all_cauchy_hold = False
                if c_bound < bound_f:
                    cauchy_beats_leibniz_count += 1
                if bound_h_f < c_bound:
                    harmonic_beats_cauchy_count += 1
                cauchy_over_leibniz_n.append(c_bound / bound_f)

                if (n, ts_str, us_str) in benchmark_set:
                    benchmark_samples.append({
                        "n": n,
                        "t": t_f,
                        "u": u_f,
                        "exact_deriv_n": float(exact_deriv_n),
                        "abs_exact_deriv_n": abs_exact_f,
                        "leibniz_two_stage_bound": bound_f,
                        "harmonic_single_stage_bound": bound_h_f,
                        "cauchy_opt_bound": c_bound,
                        "cauchy_opt_alpha": round(c_alpha, 4),
                        "tightness_rho": rho,
                        "tightness_rho_harmonic": rho_h,
                        "tightness_rho_cauchy": abs_exact_f / c_bound,
                    })

        rhos_sorted = sorted(rhos_n)
        rhos_h_sorted = sorted(rhos_h_n)
        per_n_summary.append({
            "n": n,
            "num_terms": (n + 1) * (n + 2) // 2,
            "min_rho": rhos_sorted[0],
            "median_rho": rhos_sorted[len(rhos_sorted) // 2],
            "max_rho": rhos_sorted[-1],
            "median_rho_harmonic": rhos_h_sorted[len(rhos_h_sorted) // 2],
            "median_cauchy_over_leibniz": sorted(cauchy_over_leibniz_n)[len(cauchy_over_leibniz_n) // 2],
        })

    assert max_exp_log_err < Decimal("1e-50"), f"exp(log) jet error too large: {max_exp_log_err}"
    assert max_factor_rel_err < Decimal("1e-50"), f"factor rel error too large: {max_factor_rel_err}"
    assert max_leibniz_rel_err < Decimal("1e-50"), f"Leibniz identity rel error too large: {max_leibniz_rel_err}"
    assert all_inequalities_hold, "Main inequality failed on grid!"
    assert all_sign_laws_hold, "Exact alternating sign law failed on grid!"
    assert all_cauchy_hold, "Cauchy bound failed on grid!"

    elapsed = round(time.perf_counter() - t0, 3)

    report = {
        "problem_id": "mo-331407",
        "proof_file": proof_path,
        "statement_file": stmt_path,
        "proof_sha256": proof_sha,
        "statement_sha256": stmt_sha,
        "decimal_precision_digits": 60,
        "runtime_seconds": elapsed,
        "static_hygiene": hygiene,
        "jet_and_leibniz_verification": {
            "n_values": ns,
            "t_grid": [float(x) for x in ts],
            "u_grid": [float(x) for x in us],
            "total_grid_points": total_grid_points,
            "total_double_sum_terms_checked": total_double_sum_terms,
            "max_exp_log_jet_abs_err": f"{max_exp_log_err:.2e}",
            "max_factor_deriv_rel_err": f"{max_factor_rel_err:.2e}",
            "max_leibniz_identity_rel_err": f"{max_leibniz_rel_err:.2e}",
            "all_inequalities_verified": all_inequalities_hold,
            "all_harmonic_inner_identities_verified": True,
            "all_sign_laws_verified": all_sign_laws_hold,
            "all_cauchy_bounds_verified": all_cauchy_hold,
            "global_max_tightness_rho": {
                "rho": round(global_max_rho[0], 6),
                "at": global_max_rho[1],
            },
            "global_min_tightness_rho": {
                "rho": global_min_rho[0],
                "at": global_min_rho[1],
            },
            "cauchy_beats_two_stage_leibniz_count": cauchy_beats_leibniz_count,
            "harmonic_single_stage_beats_cauchy_count": harmonic_beats_cauchy_count,
            "per_n_summary": per_n_summary,
            "benchmark_samples": benchmark_samples,
        },
        "overall_status": "PASS",
    }

    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(f"[STAGE 1 PASS] Verified {total_grid_points} grid points ({total_double_sum_terms} Leibniz terms) in {elapsed}s.")
    print(f"  Proof SHA-256: {proof_sha}")
    print(f"  Max Leibniz rel err: {max_leibniz_rel_err:.2e} | Max rho: {global_max_rho[0]:.6f} at {global_max_rho[1]}")
    print(f"  Min rho: {global_min_rho[0]:.6e} at {global_min_rho[1]}")
    print(f"  Cauchy < Two-Stage Leibniz: {cauchy_beats_leibniz_count}/{total_grid_points} | Harmonic-Single-Stage < Cauchy: {harmonic_beats_cauchy_count}/{total_grid_points}")


if __name__ == "__main__":
    main()
