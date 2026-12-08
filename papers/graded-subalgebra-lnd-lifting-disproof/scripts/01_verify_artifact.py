#!/usr/bin/env python3
r"""Stage 1: Independent Exact-Arithmetic Verification for mo-124897 (OMA.disproof).

Pure Python 3 standard library verifier (exact fractions.Fraction polynomial arithmetic,
sharing zero code with Lean 4 or Mathlib). Validates:
  1. Static Lean 4 hygiene: SHA-256 checksums, line/byte/declaration counts, zero forbidden
     tokens (sorry/admit/axiom/native_decide/unsafe/implemented_by/extern), and exact
     OMA.disproof interface signature.
  2. Polynomial ring Q[X] (subset of C[X]) and derivation D = d/dX: linearity, Leibniz rule,
     local nilpotency with sharp index deg(f) + 1, filtration A_i = ker D^{i+1}, and
     multiplicative compatibility A_i * A_j <= A_{i+j}.
  3. Even-degree graded subalgebra evenSub (C = C[X^2] inside gr_D(C[X])): nestedness
     A_{i-1} <= S_i <= A_i, unit membership 1 in S_0, and multiplicative closure across all
     four parity combinations.
  4. Non-liftability contradiction: verifies that for every decomposition X^2 = b + r with
     b in A_2 and r in A_1, D(b) in A_1 \ A_0 forces D^2(b) = 2 != 0, refuting any
     D-invariant lifting B with gr_D(B) = evenSub.
  5. Structural landscape: classifies all numerical-submonoid graded subalgebras C_M generated
     by subsets of {1..8} (only {0} and N lift; evenSub is minimal-degree obstruction i=2->1),
     verifies Heden's Edit 3 non-uniqueness in Q[x,y] (B_1 = Q[y] vs B_2 = Q[y+x]), and
     checks Heden's Edit 2 SL_2 locally nilpotent derivation ideal chain.
"""
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import itertools
import json
import math
import os
import re
import sys
import time


# ---------------------------------------------------------------------------
# 1. Exact Univariate Polynomial Arithmetic over Q (coefficients as tuple[Fraction, ...])
# ---------------------------------------------------------------------------

def poly_trim(coeffs: list[Fraction]) -> tuple[Fraction, ...]:
    c = list(coeffs)
    while c and c[-1] == 0:
        c.pop()
    return tuple(c)


def poly_zero() -> tuple[Fraction, ...]:
    return ()


def poly_const(val) -> tuple[Fraction, ...]:
    f = Fraction(val)
    return () if f == 0 else (f,)


def poly_monomial(deg: int, coeff=1) -> tuple[Fraction, ...]:
    f = Fraction(coeff)
    if f == 0:
        return ()
    return (Fraction(0),) * deg + (f,)


def poly_deg(p: tuple[Fraction, ...]) -> int:
    """Mathematical degree: -1 for the zero polynomial, else >= 0."""
    return len(p) - 1


def poly_nat_deg(p: tuple[Fraction, ...]) -> int:
    """Mathlib natDegree: 0 for zero and constant polynomials."""
    return max(0, len(p) - 1)


def poly_add(p: tuple[Fraction, ...], q: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    n = max(len(p), len(q))
    out = [
        (p[i] if i < len(p) else Fraction(0)) + (q[i] if i < len(q) else Fraction(0))
        for i in range(n)
    ]
    return poly_trim(out)


def poly_sub(p: tuple[Fraction, ...], q: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    n = max(len(p), len(q))
    out = [
        (p[i] if i < len(p) else Fraction(0)) - (q[i] if i < len(q) else Fraction(0))
        for i in range(n)
    ]
    return poly_trim(out)


def poly_scale(c, p: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    fc = Fraction(c)
    if fc == 0 or not p:
        return ()
    return poly_trim([fc * a for a in p])


def poly_mul(p: tuple[Fraction, ...], q: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    if not p or not q:
        return ()
    out = [Fraction(0)] * (len(p) + len(q) - 1)
    for i, a in enumerate(p):
        if a == 0:
            continue
        for j, b in enumerate(q):
            if b != 0:
                out[i + j] += a * b
    return poly_trim(out)


def poly_deriv(p: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    if len(p) <= 1:
        return ()
    return poly_trim([p[i] * i for i in range(1, len(p))])


def poly_deriv_pow(p: tuple[Fraction, ...], k: int) -> tuple[Fraction, ...]:
    cur = p
    for _ in range(k):
        cur = poly_deriv(cur)
    return cur


def in_filt(p: tuple[Fraction, ...], i: int) -> bool:
    """Membership in A_i = ker D^{i+1}."""
    return poly_deriv_pow(p, i + 1) == ()


def in_filt_prev(p: tuple[Fraction, ...], i: int) -> bool:
    """Membership in A_{i-1}, with A_{-1} = {0}."""
    if i == 0:
        return p == ()
    return in_filt(p, i - 1)


def in_even_sub(p: tuple[Fraction, ...], i: int) -> bool:
    """Membership in evenSub i: A_i if i even, else A_{i-1}."""
    return in_filt(p, i) if (i % 2 == 0) else in_filt_prev(p, i)


# ---------------------------------------------------------------------------
# 2. Exact Multivariate Polynomial Arithmetic over Q (dict[tuple[int, ...], Fraction])
# ---------------------------------------------------------------------------

def mpoly_clean(d: dict) -> dict:
    return {k: v for k, v in d.items() if v != 0}


def mpoly_add(a: dict, b: dict) -> dict:
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, Fraction(0)) + v
    return mpoly_clean(out)


def mpoly_sub(a: dict, b: dict) -> dict:
    out = dict(a)
    for k, v in b.items():
        out[k] = out.get(k, Fraction(0)) - v
    return mpoly_clean(out)


def mpoly_mul(a: dict, b: dict) -> dict:
    out: dict = {}
    for k1, v1 in a.items():
        for k2, v2 in b.items():
            k = tuple(e1 + e2 for e1, e2 in zip(k1, k2))
            out[k] = out.get(k, Fraction(0)) + v1 * v2
    return mpoly_clean(out)


def mpoly_pow(a: dict, n: int, nvars: int) -> dict:
    res = {(0,) * nvars: Fraction(1)}
    base = a
    e = n
    while e > 0:
        if e & 1:
            res = mpoly_mul(res, base)
        base = mpoly_mul(base, base)
        e >>= 1
    return res


def mpoly_partial(a: dict, var_idx: int) -> dict:
    out: dict = {}
    for k, v in a.items():
        exp = k[var_idx]
        if exp > 0:
            nk = list(k)
            nk[var_idx] = exp - 1
            tk = tuple(nk)
            out[tk] = out.get(tk, Fraction(0)) + v * exp
    return mpoly_clean(out)


# ---------------------------------------------------------------------------
# 3. Static Lean 4 Hygiene Audit
# ---------------------------------------------------------------------------

def strip_lean_comments_and_strings(src: str) -> str:
    # Remove block comments /- ... -/ (non-nested suffices here; iterate for safety)
    s = src
    while True:
        ns = re.sub(r"/-.*?-/", " ", s, flags=re.DOTALL)
        if ns == s:
            break
        s = ns
    s = re.sub(r"--[^\n]*", " ", s)
    s = re.sub(r'"(?:\\.|[^"\\])*"', '""', s)
    return s


def audit_lean_hygiene(proof_path: str, stmt_path: str) -> dict:
    proof_raw = open(proof_path, "rb").read()
    stmt_raw = open(stmt_path, "rb").read()
    proof_txt = proof_raw.decode("utf-8")
    stmt_txt = stmt_raw.decode("utf-8")

    proof_sha = hashlib.sha256(proof_raw).hexdigest()
    stmt_sha = hashlib.sha256(stmt_raw).hexdigest()

    cleaned = strip_lean_comments_and_strings(proof_txt)
    forbidden = ["sorry", "admit", "axiom", "native_decide", "unsafe", "implemented_by", "extern"]
    forbidden_hits = {}
    for tok in forbidden:
        hits = re.findall(rf"\b{re.escape(tok)}\b", cleaned)
        if hits:
            forbidden_hits[tok] = len(hits)

    # Count declarations in proof
    def_re = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:noncomputable\s+)?def\s+([A-Za-z0-9_.']+)", re.M)
    lemma_re = re.compile(r"^\s*(?:private\s+|protected\s+)?lemma\s+([A-Za-z0-9_.']+)", re.M)
    thm_re = re.compile(r"^\s*(?:private\s+|protected\s+)?theorem\s+([A-Za-z0-9_.']+)", re.M)
    inst_re = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:noncomputable\s+)?instance\b", re.M)

    proof_defs = def_re.findall(cleaned)
    proof_lemmas = lemma_re.findall(cleaned)
    proof_thms = thm_re.findall(cleaned)
    proof_insts = inst_re.findall(cleaned)

    stmt_cleaned = strip_lean_comments_and_strings(stmt_txt)
    stmt_defs = def_re.findall(stmt_cleaned)
    stmt_thms = thm_re.findall(stmt_cleaned)

    has_import = "import OMAStatements.S_mo_124897" in proof_txt
    has_disproof_sig = "theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_124897.main)" in proof_txt

    assert len(forbidden_hits) == 0, f"Forbidden tokens detected: {forbidden_hits}"
    assert has_import, "Missing import OMAStatements.S_mo_124897"
    assert has_disproof_sig, "Missing exact OMA.disproof signature"

    return {
        "proof_sha256": proof_sha,
        "statement_sha256": stmt_sha,
        "static_hygiene": {
            "proof_lines": len(proof_txt.splitlines()),
            "proof_bytes": len(proof_raw),
            "statement_lines": len(stmt_txt.splitlines()),
            "statement_bytes": len(stmt_raw),
            "proof_definitions": proof_defs,
            "proof_definition_count": len(proof_defs),
            "proof_lemmas": proof_lemmas,
            "proof_theorems": proof_thms,
            "proof_theorem_and_lemma_count": len(proof_lemmas) + len(proof_thms),
            "proof_instance_count": len(proof_insts),
            "statement_definitions": stmt_defs,
            "statement_definition_count": len(stmt_defs),
            "statement_theorem_count": len(stmt_thms),
            "forbidden_token_hits": forbidden_hits,
            "has_exact_import": has_import,
            "has_exact_disproof_signature": has_disproof_sig,
            "pass": True,
        },
    }


# ---------------------------------------------------------------------------
# 4. Independent Verification of Derivation, Filtration, evenSub, & Obstruction
# ---------------------------------------------------------------------------

def verify_derivation_and_filtration() -> dict:
    # Build deterministic sample of polynomials of degree <= 3 with coefficients in {-1, 0, 1}
    # Total: 3^4 = 81 polynomials -> 81 * 81 = 6,561 ordered pairs for Leibniz + linearity checks
    polys = [
        poly_trim([Fraction(c0), Fraction(c1), Fraction(c2), Fraction(c3)])
        for c0, c1, c2, c3 in itertools.product((-1, 0, 1), repeat=4)
    ]
    assert len(polys) == 81

    # D(1) = 0
    assert poly_deriv(poly_const(1)) == ()

    # Linearity and Leibniz rule over all 6,561 pairs
    scalars = [Fraction(-2), Fraction(3, 2)]
    leibniz_checks = 0
    linearity_checks = 0
    for f in polys:
        for g in polys:
            # Leibniz: D(f*g) = f*D(g) + g*D(f)
            lhs = poly_deriv(poly_mul(f, g))
            rhs = poly_add(poly_mul(f, poly_deriv(g)), poly_mul(g, poly_deriv(f)))
            assert lhs == rhs, f"Leibniz failed on {f}, {g}"
            leibniz_checks += 1
        for alpha in scalars:
            assert poly_deriv(poly_scale(alpha, f)) == poly_scale(alpha, poly_deriv(f))
            linearity_checks += 1
    for f, g in itertools.islice(itertools.product(polys, polys), 500):
        assert poly_deriv(poly_add(f, g)) == poly_add(poly_deriv(f), poly_deriv(g))
        linearity_checks += 1

    # Local nilpotency & sharp nilpotency index on all 81 polynomials + monomials up to degree 12
    nilpotency_checks = 0
    for f in polys:
        nd = poly_nat_deg(f)
        assert poly_deriv_pow(f, nd + 1) == ()
        if f != ():
            assert poly_deriv_pow(f, nd) != ()
        nilpotency_checks += 1

    # Exact filtration A_i = ker D^{i+1} = {deg <= i} up to degree 12
    max_deg = 12
    monomial_factorial_witnesses = []
    for i in range(max_deg + 1):
        xi = poly_monomial(i)
        assert in_filt(xi, i), f"X^{i} not in A_{i}"
        assert not in_filt_prev(xi, i), f"X^{i} unexpectedly in A_{i-1}"
        # Verify D^i(X^i) = i! != 0 and D^{i+1}(X^i) = 0
        di_xi = poly_deriv_pow(xi, i)
        assert di_xi == poly_const(math.factorial(i))
        assert poly_deriv_pow(xi, i + 1) == ()
        monomial_factorial_witnesses.append({"degree": i, "D_i_X_i": math.factorial(i)})

    # Verify filt_mul_mem: A_i * A_j <= A_{i+j} for all 0 <= i, j <= 8 on basis monomials and polys
    filt_mul_checks = 0
    for i in range(9):
        for j in range(9):
            for p in range(i + 1):
                for q in range(j + 1):
                    a = poly_monomial(p)
                    b = poly_monomial(q)
                    assert in_filt(a, i) and in_filt(b, j)
                    assert in_filt(poly_mul(a, b), i + j)
                    filt_mul_checks += 1

    return {
        "sample_polynomial_count": len(polys),
        "leibniz_pair_checks": leibniz_checks,
        "linearity_checks": linearity_checks,
        "local_nilpotency_checks": nilpotency_checks,
        "filtration_monomial_max_degree": max_deg,
        "filt_mul_mem_checks": filt_mul_checks,
        "D_2_X_2_exact": int(poly_deriv_pow(poly_monomial(2), 2)[0]),
        "pass": True,
    }


def verify_even_sub_and_contradiction() -> dict:
    max_i = 10
    # 1. Verify A_{i-1} <= S_i <= A_i and dimensions
    graded_dims = []
    for i in range(max_i + 1):
        # Test basis monomials X^0, ..., X^{max_i}
        prev_basis = [d for d in range(max_i + 1) if in_filt_prev(poly_monomial(d), i)]
        sub_basis = [d for d in range(max_i + 1) if in_even_sub(poly_monomial(d), i)]
        filt_basis = [d for d in range(max_i + 1) if in_filt(poly_monomial(d), i)]
        assert set(prev_basis).issubset(set(sub_basis))
        assert set(sub_basis).issubset(set(filt_basis))
        graded_dims.append({
            "degree": i,
            "dim_A_prev": len(prev_basis),
            "dim_S_i": len(sub_basis),
            "dim_A_i": len(filt_basis),
            "dim_C_i": len(sub_basis) - len(prev_basis),
        })

    # 2. Verify 1 in S_0
    assert in_even_sub(poly_const(1), 0)

    # 3. Verify S_i * S_j <= S_{i+j} across all 0 <= i, j <= 8 on all basis monomials + sums
    parity_counts = {"even_even": 0, "even_odd": 0, "odd_even": 0, "odd_odd": 0}
    for i in range(9):
        bi = [poly_monomial(d) for d in range(i + 1) if in_even_sub(poly_monomial(d), i)]
        bi.append(poly_zero())
        if len(bi) >= 2:
            bi.append(poly_add(bi[0], poly_scale(Fraction(2, 3), bi[-2])))
        for j in range(9):
            bj = [poly_monomial(d) for d in range(j + 1) if in_even_sub(poly_monomial(d), j)]
            bj.append(poly_zero())
            if len(bj) >= 2:
                bj.append(poly_add(bj[0], poly_scale(Fraction(-5, 7), bj[-2])))
            pkey = ("even" if i % 2 == 0 else "odd") + "_" + ("even" if j % 2 == 0 else "odd")
            for a in bi:
                assert in_even_sub(a, i)
                for b in bj:
                    assert in_even_sub(b, j)
                    prod = poly_mul(a, b)
                    assert in_even_sub(prod, i + j), f"Closure failed at ({i},{j}) for {a}, {b}"
                    parity_counts[pkey] += 1

    # 4. Exact obstruction verification at degree 2 -> 1:
    # Any b in A_2, r in A_1 with b + r = X^2 has r = c0 + c1*X and b = X^2 - c1*X - c0.
    # Verify across 121 rational pairs (c0, c1) in {-5/2, ..., 5/2}^2:
    #   b in A_2, r in A_1, b + r = X^2, D(b) in A_1, D(b) NOT in S_1 = A_0,
    #   D^2(b) = 2, D^2(r) = 0, D^2(X^2) = 2 != 0.
    x2 = poly_monomial(2)
    grid = [Fraction(k, 2) for k in range(-5, 6)]
    obstruction_grid_checks = 0
    for c0 in grid:
        for c1 in grid:
            r = poly_trim([c0, c1])
            b = poly_sub(x2, r)
            assert poly_add(b, r) == x2
            assert in_filt(b, 2)
            assert in_filt(r, 1)
            db = poly_deriv(b)
            assert in_filt(db, 1)
            assert not in_even_sub(db, 1), "D(b) cannot lie in S_1 = A_0!"
            d2b = poly_deriv_pow(b, 2)
            d2r = poly_deriv_pow(r, 2)
            d2x2 = poly_deriv_pow(x2, 2)
            assert d2b == poly_const(2)
            assert d2r == ()
            assert d2x2 == poly_const(2)
            assert poly_add(d2b, d2r) == d2x2
            obstruction_grid_checks += 1

    return {
        "max_degree_checked": max_i,
        "graded_dimensions": graded_dims,
        "unit_in_S_0": True,
        "closure_checks_by_parity": parity_counts,
        "total_closure_checks": sum(parity_counts.values()),
        "obstruction_grid_checks": obstruction_grid_checks,
        "contradiction_constant": 2,
        "pass": True,
    }


def verify_landscape_and_heden_remarks() -> dict:
    # 1. Enumerate all distinct additive submonoids M <= N generated by subsets of {1..8}
    # Represent each submonoid uniquely by its boolean membership pattern up to bound B=64
    # (for generators <= 8, Frobenius number <= 7*8 - 7 - 8 = 41 < 64, so pattern up to 64
    # uniquely identifies the submonoid!).
    B = 64
    monoids = {}
    for mask in range(1 << 8):
        gens = [g for g in range(1, 9) if (mask >> (g - 1)) & 1]
        dp = [False] * (B + 1)
        dp[0] = True
        for g in gens:
            for s in range(g, B + 1):
                if dp[s - g]:
                    dp[s] = True
        sig = tuple(dp)
        if sig not in monoids:
            nonzero = [i for i in range(1, B + 1) if dp[i]]
            min_pos = nonzero[0] if nonzero else None
            # gr(D)-invariance: for every i >= 1 in M, i-1 must also be in M
            gr_d_invariant = all(dp[i - 1] for i in range(1, B + 1) if dp[i])
            monoids[sig] = {
                "min_positive_element": min_pos,
                "gr_d_invariant": gr_d_invariant,
                "obstruction_degree": (None if gr_d_invariant else min_pos),
                "obstruction_factorial": (None if gr_d_invariant else math.factorial(min_pos)),
                "sample_generators": gens,
            }

    total_monoids = len(monoids)
    liftable_monoids = [v for v in monoids.values() if v["gr_d_invariant"]]
    non_liftable = [v for v in monoids.values() if not v["gr_d_invariant"]]
    assert len(liftable_monoids) == 2, f"Expected exactly 2 liftable monoids ({{0}} and N), got {len(liftable_monoids)}"

    min_obs_deg = min(v["obstruction_degree"] for v in non_liftable)
    assert min_obs_deg == 2

    # Distribution of obstruction degree across non-liftable submonoids
    obs_dist: dict[str, int] = {}
    for v in non_liftable:
        k = str(v["obstruction_degree"])
        obs_dist[k] = obs_dist.get(k, 0) + 1

    # Check cyclic submonoids m*N for m = 2..10
    cyclic_checks = []
    for m in range(2, 11):
        xm = poly_monomial(m)
        dm_xm = poly_deriv_pow(xm, m)
        assert dm_xm == poly_const(math.factorial(m))
        cyclic_checks.append({
            "m": m,
            "obstruction_transition": f"{m} -> {m - 1}",
            "D_m_X_m": math.factorial(m),
        })

    # 2. Verify Heden's Edit 3 (non-uniqueness of D-invariant lifting B in Q[x,y], D = d/dy):
    # Variables: (x, y) -> index 0 is x, index 1 is y.
    # B_1 = Q[y], B_2 = Q[y + x]. Both are D-invariant since D(y) = 1 in B_1 and D(y+x) = 1 in B_2.
    # For every n = 0..6, (y+x)^n - y^n has y-degree <= n-1, hence lies in A_{n-1} = ker D^n!
    var_x = {(1, 0): Fraction(1)}
    var_y = {(0, 1): Fraction(1)}
    y_plus_x = mpoly_add(var_y, var_x)
    assert mpoly_partial(var_y, 1) == {(0, 0): Fraction(1)}
    assert mpoly_partial(y_plus_x, 1) == {(0, 0): Fraction(1)}
    assert y_plus_x != var_y
    edit3_max_deg = 6
    for n in range(edit3_max_deg + 1):
        diff = mpoly_sub(mpoly_pow(y_plus_x, n, 2), mpoly_pow(var_y, n, 2))
        # Check D^n(diff) == 0 (for n=0, diff == 0)
        cur = diff
        for _ in range(n):
            cur = mpoly_partial(cur, 1)
        assert cur == {}, f"Edit 3 graded equality failed at degree {n}"

    # 3. Verify Heden's Edit 2 motivating example: O(SL_2) = Q[x,y,u,v]/(xv - yu - 1)
    # Variables: (x, y, u, v) -> indices 0, 1, 2, 3.
    # D(x)=0, D(y)=0, D(u)=x, D(v)=y => D(f) = x * df/du + y * df/dv.
    def sl2_deriv(f: dict) -> dict:
        vx = {(1, 0, 0, 0): Fraction(1)}
        vy = {(0, 1, 0, 0): Fraction(1)}
        return mpoly_add(mpoly_mul(vx, mpoly_partial(f, 2)), mpoly_mul(vy, mpoly_partial(f, 3)))

    # Check ideal invariance: D(xv - yu - 1) == 0 identically!
    rel = {
        (1, 0, 0, 1): Fraction(1),   # xv
        (0, 1, 1, 0): Fraction(-1),  # -yu
        (0, 0, 0, 0): Fraction(-1),  # -1
    }
    assert sl2_deriv(rel) == {}, "D must annihilate (xv - yu - 1)!"
    # Check D^n(u^a v^b) = n! x^a y^b for a+b = n (n = 0..3), spanning (x,y)^n!
    vu = {(0, 0, 1, 0): Fraction(1)}
    vv = {(0, 0, 0, 1): Fraction(1)}
    vx = {(1, 0, 0, 0): Fraction(1)}
    vy = {(0, 1, 0, 0): Fraction(1)}
    sl2_monomial_checks = 0
    for n in range(4):
        for a in range(n + 1):
            b = n - a
            f = mpoly_mul(mpoly_pow(vu, a, 4), mpoly_pow(vv, b, 4))
            cur = f
            for _ in range(n):
                cur = sl2_deriv(cur)
            expected = mpoly_mul(
                {(0, 0, 0, 0): Fraction(math.factorial(n))},
                mpoly_mul(mpoly_pow(vx, a, 4), mpoly_pow(vy, b, 4)),
            )
            assert cur == expected, f"SL_2 ideal check failed at ({a},{b})"
            assert sl2_deriv(cur) == {}
            sl2_monomial_checks += 1

    return {
        "submonoids_generated_in_1_to_8": {
            "total_distinct_submonoids": total_monoids,
            "liftable_count": len(liftable_monoids),
            "non_liftable_count": len(non_liftable),
            "minimal_obstruction_degree": min_obs_deg,
            "obstruction_degree_distribution": obs_dist,
        },
        "cyclic_submonoid_obstructions": cyclic_checks,
        "heden_edit3_nonuniqueness_verified": {
            "algebra": "Q[x,y]",
            "derivation": "d/dy",
            "B1": "Q[y]",
            "B2": "Q[y+x]",
            "degrees_verified": edit3_max_deg,
            "distinct_subalgebras_same_gr": True,
        },
        "heden_edit2_sl2_example_verified": {
            "relation_annihilated": True,
            "monomial_ideal_checks": sl2_monomial_checks,
        },
        "pass": True,
    }


def main():
    t0 = time.perf_counter()
    if len(sys.argv) < 4:
        print("Usage: 01_verify_artifact.py <proof.lean> <statement.lean> <out.json>", file=sys.stderr)
        sys.exit(2)
    proof_path, stmt_path, out_path = sys.argv[1], sys.argv[2], sys.argv[3]

    hygiene = audit_lean_hygiene(proof_path, stmt_path)
    deriv_filt = verify_derivation_and_filtration()
    even_obs = verify_even_sub_and_contradiction()
    landscape = verify_landscape_and_heden_remarks()
    elapsed = round(time.perf_counter() - t0, 4)

    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": "mo-124897",
        "polarity": "disproof",
        "proof_sha256": hygiene["proof_sha256"],
        "statement_sha256": hygiene["statement_sha256"],
        "static_hygiene": hygiene["static_hygiene"],
        "derivation_and_filtration_verification": deriv_filt,
        "even_subalgebra_and_obstruction_verification": even_obs,
        "structural_landscape_and_remarks_verification": landscape,
        "elapsed_seconds": elapsed,
        "overall_status": "PASS",
    }

    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
