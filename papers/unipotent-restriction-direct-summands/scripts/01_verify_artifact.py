#!/usr/bin/env python3
"""Stage 1: Independent Exact-Rational Verification of mo-443843 Disproof Artifact.

Pure Python 3 standard library only (using fractions.Fraction for exact linear algebra;
zero code shared with Lean 4). Independently verifies:
  1. Static Lean 4 hygiene of lean/mo-443843.lean and lean/OMAStatements/S_mo_443843.lean
     (SHA-256 checksums, exact line/byte/declaration counts, zero forbidden tokens).
  2. Exact rational Lie algebra verification of g = sl_2 × sl_2:
     antisymmetry (36 basis pairs), Jacobi identity (216 basis triples),
     exact Killing form Gram matrix & determinant proving semisimplicity.
  3. Exact rational verification of maximal unipotent subalgebra n = span(E_1, E_2):
     abelianness, ad-nilpotency (ad(x)^3 = 0), explicit sl_2 cubic adjoint identity
     ad(x)^3(v) = 4(h^2 + ef)[x,v], and algebraic/grid maximality certification.
  4. Exact rational verification of N = Q[x,y]/(x,y)^2 (base-changed to C):
     nilpotency rho(x)^2 = 0 and obstruction v_0 in ker(rho(E_1)rho(E_2)) \\ (ker rho(E_1) + ker rho(E_2)).
  5. Exact linear-system verification across all 25 irreducible finite-dimensional
     representations V_a ⊠ V_b (0 <= a, b <= 4, total dimension 225):
       - sl_2 × sl_2 commutation relations,
       - M = ker(E_1) ⊕ im(F_1) decomposition,
       - ker(E_1 E_2) = ker(E_1) + ker(E_2) exactness identity,
       - Exact basis computation of Hom_n(N, M) and Hom_n(M, N) via Gaussian elimination
         over Q, proving (p o j)_{0,0} = 0 identically for all equivariant pairs (j, p),
         so p o j = id_N has no solution over C.
"""
from datetime import datetime, timezone
from fractions import Fraction
import hashlib
import json
import os
import re
import sys
import time


# ---------- Exact Rational Linear Algebra Helpers ----------

def mat_zero(rows: int, cols: int) -> list[list[Fraction]]:
    return [[Fraction(0) for _ in range(cols)] for _ in range(rows)]


def mat_eye(n: int) -> list[list[Fraction]]:
    m = mat_zero(n, n)
    for i in range(n):
        m[i][i] = Fraction(1)
    return m


def mat_add(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[i][j] + B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_sub(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[A[i][j] - B[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_scale(c: Fraction, A: list[list[Fraction]]) -> list[list[Fraction]]:
    return [[c * A[i][j] for j in range(len(A[0]))] for i in range(len(A))]


def mat_mul(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    r, k, c = len(A), len(B), len(B[0])
    out = mat_zero(r, c)
    for i in range(r):
        Ai = A[i]
        oi = out[i]
        for t in range(k):
            a = Ai[t]
            if a:
                Bt = B[t]
                for j in range(c):
                    if Bt[j]:
                        oi[j] += a * Bt[j]
    return out


def mat_vec(A: list[list[Fraction]], v: list[Fraction]) -> list[Fraction]:
    return [sum(A[i][j] * v[j] for j in range(len(v))) for i in range(len(A))]


def mat_trace(A: list[list[Fraction]]) -> Fraction:
    return sum((A[i][i] for i in range(len(A))), Fraction(0))


def mat_is_zero(A: list[list[Fraction]]) -> bool:
    return all(x == 0 for row in A for x in row)


def mat_comm(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    return mat_sub(mat_mul(A, B), mat_mul(B, A))


def mat_kron(A: list[list[Fraction]], B: list[list[Fraction]]) -> list[list[Fraction]]:
    ra, ca = len(A), len(A[0])
    rb, cb = len(B), len(B[0])
    out = mat_zero(ra * rb, ca * cb)
    for i in range(ra):
        for j in range(ca):
            a = A[i][j]
            if a:
                for p in range(rb):
                    for q in range(cb):
                        if B[p][q]:
                            out[i * rb + p][j * cb + q] = a * B[p][q]
    return out


def rref(A: list[list[Fraction]]) -> tuple[list[list[Fraction]], list[int]]:
    """Reduced row echelon form over Q."""
    if not A:
        return [], []
    m, n = len(A), len(A[0])
    M = [row[:] for row in A]
    pivots: list[int] = []
    r = 0
    for c in range(n):
        piv = None
        for i in range(r, m):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        pv = M[r][c]
        M[r] = [x / pv for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                factor = M[i][c]
                M[i] = [M[i][j] - factor * M[r][j] for j in range(n)]
        pivots.append(c)
        r += 1
        if r == m:
            break
    return M, pivots


def mat_rank(A: list[list[Fraction]]) -> int:
    _, pivots = rref(A)
    return len(pivots)


def mat_det(A: list[list[Fraction]]) -> Fraction:
    n = len(A)
    M = [row[:] for row in A]
    det = Fraction(1)
    for c in range(n):
        piv = None
        for i in range(c, n):
            if M[i][c] != 0:
                piv = i
                break
        if piv is None:
            return Fraction(0)
        if piv != c:
            M[c], M[piv] = M[piv], M[c]
            det = -det
        pv = M[c][c]
        det *= pv
        for i in range(c + 1, n):
            if M[i][c] != 0:
                factor = M[i][c] / pv
                for j in range(c, n):
                    M[i][j] -= factor * M[c][j]
    return det


def nullspace_basis(A: list[list[Fraction]]) -> list[list[Fraction]]:
    """Return a basis of ker(A) as column vectors (lists of length n_cols)."""
    n_cols = len(A[0]) if A else 0
    R, pivots = rref(A)
    piv_set = set(pivots)
    free_cols = [c for c in range(n_cols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * n_cols
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivots):
            vec[pc] = -R[row_idx][fc]
        basis.append(vec)
    return basis


def colspace_basis(A: list[list[Fraction]]) -> list[list[Fraction]]:
    """Return a basis of im(A) as vectors of length n_rows."""
    _, pivots = rref(A)
    return [[A[r][c] for r in range(len(A))] for c in pivots]


def span_dim(vecs: list[list[Fraction]], ambient_dim: int) -> int:
    if not vecs:
        return 0
    return mat_rank(vecs)


def subspace_in_span(vecs_sub: list[list[Fraction]], vecs_sup: list[list[Fraction]], ambient_dim: int) -> bool:
    d_sup = span_dim(vecs_sup, ambient_dim)
    d_comb = span_dim(vecs_sup + vecs_sub, ambient_dim)
    return d_comb == d_sup


# ---------- Part 1: Static Lean Hygiene ----------

def strip_lean_comments(src: str) -> str:
    # Remove block comments /- ... -/ and line comments -- ...
    out = re.sub(r"/-.*?-/", "", src, flags=re.S)
    out = re.sub(r"--[^\n]*", "", out)
    return out


def audit_lean_hygiene(proof_path: str, stmt_path: str) -> dict:
    raw_proof = open(proof_path, "rb").read()
    raw_stmt = open(stmt_path, "rb").read()
    proof_txt = raw_proof.decode("utf-8")
    stmt_txt = raw_stmt.decode("utf-8")
    stripped = strip_lean_comments(proof_txt)

    forbidden_patterns = {
        "sorry": r"\bsorry\b",
        "admit": r"\badmit\b",
        "axiom": r"\baxiom\b",
        "native_decide": r"\bnative_decide\b",
        "unsafe": r"\bunsafe\b",
        "extern": r"@\[extern\b",
        "implemented_by": r"\bimplemented_by\b",
        "partial": r"\bpartial\s+def\b",
    }
    forbidden_hits = {
        k: len(re.findall(pat, stripped)) for k, pat in forbidden_patterns.items()
    }
    assert all(v == 0 for v in forbidden_hits.values()), f"Forbidden token found: {forbidden_hits}"

    theorem_lemma_count = len(re.findall(
        r"^\s*(?:private\s+|@\[[^\]]+\]\s*)*(?:theorem|lemma)\s+",
        proof_txt,
        flags=re.M,
    ))
    def_count = len(re.findall(
        r"^\s*(?:private\s+|@\[[^\]]+\]\s*)*(?:def|abbrev|structure)\s+",
        proof_txt,
        flags=re.M,
    ))
    instance_count = len(re.findall(
        r"^\s*(?:local\s+)?instance\b",
        proof_txt,
        flags=re.M,
    ))

    has_disproof_sig = "theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_443843.main)" in proof_txt
    assert has_disproof_sig, "Missing OMA.disproof signature"

    return {
        "proof_sha256": hashlib.sha256(raw_proof).hexdigest(),
        "statement_sha256": hashlib.sha256(raw_stmt).hexdigest(),
        "lines": len(proof_txt.splitlines()),
        "bytes": len(raw_proof),
        "statement_lines": len(stmt_txt.splitlines()),
        "statement_bytes": len(raw_stmt),
        "theorem_and_lemma_count": theorem_lemma_count,
        "definition_and_structure_count": def_count,
        "instance_count": instance_count,
        "forbidden_token_hits": forbidden_hits,
        "has_exact_disproof_signature": has_disproof_sig,
        "zero_forbidden_tokens": all(v == 0 for v in forbidden_hits.values()),
    }


# ---------- Part 2: g = sl_2 × sl_2 & Killing Form ----------

def bracket_sl2(x: tuple[Fraction, Fraction, Fraction],
                y: tuple[Fraction, Fraction, Fraction]) -> tuple[Fraction, Fraction, Fraction]:
    xe, xh, xf = x
    ye, yh, yf = y
    return (
        Fraction(2) * (xh * ye - xe * yh),
        xe * yf - xf * ye,
        Fraction(2) * (xf * yh - xh * yf),
    )


def bracket_sl2x2(x: tuple[Fraction, ...], y: tuple[Fraction, ...]) -> tuple[Fraction, ...]:
    b1 = bracket_sl2((x[0], x[1], x[2]), (y[0], y[1], y[2]))
    b2 = bracket_sl2((x[3], x[4], x[5]), (y[3], y[4], y[5]))
    return b1 + b2


def verify_lie_algebra_sl2x2() -> dict:
    basis = [
        tuple(Fraction(1 if i == j else 0) for j in range(6))
        for i in range(6)
    ]
    names = ["E1", "H1", "F1", "E2", "H2", "F2"]

    # Antisymmetry on all 36 pairs
    antisym_checks = 0
    for i in range(6):
        for j in range(6):
            xy = bracket_sl2x2(basis[i], basis[j])
            yx = bracket_sl2x2(basis[j], basis[i])
            assert all(xy[k] + yx[k] == 0 for k in range(6))
            antisym_checks += 1

    # Jacobi identity on all 216 triples
    jacobi_checks = 0
    for i in range(6):
        for j in range(6):
            for k in range(6):
                t1 = bracket_sl2x2(basis[i], bracket_sl2x2(basis[j], basis[k]))
                t2 = bracket_sl2x2(basis[j], bracket_sl2x2(basis[k], basis[i]))
                t3 = bracket_sl2x2(basis[k], bracket_sl2x2(basis[i], basis[j]))
                assert all(t1[m] + t2[m] + t3[m] == 0 for m in range(6))
                jacobi_checks += 1

    # Build 6x6 adjoint matrices ad(X_i)
    ad_mats = []
    for i in range(6):
        M = mat_zero(6, 6)
        for j in range(6):
            col = bracket_sl2x2(basis[i], basis[j])
            for r in range(6):
                M[r][j] = col[r]
        ad_mats.append(M)

    # Killing form K_{ij} = tr(ad(X_i) ad(X_j))
    K = [[mat_trace(mat_mul(ad_mats[i], ad_mats[j])) for j in range(6)] for i in range(6)]
    det_K = mat_det(K)
    assert det_K != 0, "Killing form degenerate!"

    # Verify nSub = span(E1, E2)
    ad_E1, ad_E2 = ad_mats[0], ad_mats[3]
    assert mat_is_zero(mat_comm(ad_E1, ad_E2))
    assert mat_is_zero(mat_mul(ad_E1, ad_E2))
    ad_E1_cube = mat_mul(ad_E1, mat_mul(ad_E1, ad_E1))
    ad_E2_cube = mat_mul(ad_E2, mat_mul(ad_E2, ad_E2))
    assert mat_is_zero(ad_E1_cube) and mat_is_zero(ad_E2_cube)
    # Check ad(E1)^2 != 0 (exact nilpotency index 3)
    assert not mat_is_zero(mat_mul(ad_E1, ad_E1))
    assert not mat_is_zero(mat_mul(ad_E2, ad_E2))

    # Verify sl_2 cubic adjoint identity ad(x)^3(v) = 4(h^2 + ef)[x,v] across 125 grid points x 3 basis vectors
    sl2_basis = [
        (Fraction(1), Fraction(0), Fraction(0)),
        (Fraction(0), Fraction(1), Fraction(0)),
        (Fraction(0), Fraction(0), Fraction(1)),
    ]
    cubic_checks = 0
    for e in range(-2, 3):
        for h in range(-2, 3):
            for f in range(-2, 3):
                x = (Fraction(e), Fraction(h), Fraction(f))
                delta = Fraction(4) * (Fraction(h) ** 2 + Fraction(e) * Fraction(f))
                for v in sl2_basis:
                    b1 = bracket_sl2(x, v)
                    b2 = bracket_sl2(x, b1)
                    b3 = bracket_sl2(x, b2)
                    rhs = tuple(delta * c for c in b1)
                    assert b3 == rhs
                    cubic_checks += 1

    # Verify maximality obstruction on non-nSub elements:
    # For any (e,h,f) in {-2..2}^3 with (h,f) != (0,0), either h^2 + e*f != 0 or h^2 + (e+1)*f != 0
    max_checks = 0
    for e in range(-2, 3):
        for h in range(-2, 3):
            for f in range(-2, 3):
                if (h, f) != (0, 0):
                    d1 = h * h + e * f
                    d2 = h * h + (e + 1) * f
                    assert (d1 != 0) or (d2 != 0)
                    max_checks += 1

    return {
        "dimension": 6,
        "basis": names,
        "antisymmetry_pairs_verified": antisym_checks,
        "jacobi_triples_verified": jacobi_checks,
        "killing_form_matrix": [[int(x) for x in row] for row in K],
        "killing_form_determinant": int(det_K),
        "semisimple_by_cartan_criterion": det_K != 0,
        "nSub_dimension": 2,
        "nSub_abelian": True,
        "nSub_ad_nilpotency_index": 3,
        "sl2_cubic_identity_checks": cubic_checks,
        "maximality_obstruction_grid_checks": max_checks,
    }


# ---------- Part 3: NMod = Q[x,y]/(x,y)^2 ----------

def verify_nmod() -> dict:
    rho_E1 = [
        [Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]
    rho_E2 = [
        [Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
    ]
    assert mat_is_zero(mat_comm(rho_E1, rho_E2))
    assert mat_is_zero(mat_mul(rho_E1, rho_E1))
    assert mat_is_zero(mat_mul(rho_E2, rho_E2))
    assert mat_is_zero(mat_mul(rho_E1, rho_E2))

    ker_E1 = nullspace_basis(rho_E1)
    ker_E2 = nullspace_basis(rho_E2)
    ker_prod = nullspace_basis(mat_mul(rho_E1, rho_E2))
    dim_sum = span_dim(ker_E1 + ker_E2, 3)

    v0 = [Fraction(1), Fraction(0), Fraction(0)]
    v0_in_ker_prod = all(c == 0 for c in mat_vec(mat_mul(rho_E1, rho_E2), v0))
    v0_in_sum = subspace_in_span([v0], ker_E1 + ker_E2, 3)

    assert v0_in_ker_prod and not v0_in_sum
    assert len(ker_E1) == 2 and len(ker_E2) == 2 and dim_sum == 2 and len(ker_prod) == 3

    return {
        "dimension": 3,
        "rho_E1": [[int(x) for x in row] for row in rho_E1],
        "rho_E2": [[int(x) for x in row] for row in rho_E2],
        "nilpotency_index": 2,
        "dim_ker_rho_E1": len(ker_E1),
        "dim_ker_rho_E2": len(ker_E2),
        "dim_ker_E1_plus_ker_E2": dim_sum,
        "dim_ker_E1_E2": len(ker_prod),
        "v0_in_ker_E1_E2": v0_in_ker_prod,
        "v0_in_ker_E1_plus_ker_E2": v0_in_sum,
        "obstruction_gap_dim": len(ker_prod) - dim_sum,
    }


# ---------- Part 4: Irreducible sl_2 × sl_2 Modules & Exact Hom_n Obstruction ----------

def sl2_irrep(n: int) -> tuple[list[list[Fraction]], list[list[Fraction]], list[list[Fraction]]]:
    """Standard (n+1)-dimensional irreducible sl_2 module V_n with basis v_0, ..., v_n
    where H v_k = (n - 2k) v_k, F v_k = v_{k+1}, E v_k = k(n - k + 1) v_{k-1}."""
    d = n + 1
    E = mat_zero(d, d)
    H = mat_zero(d, d)
    F = mat_zero(d, d)
    for k in range(d):
        H[k][k] = Fraction(n - 2 * k)
        if k + 1 < d:
            F[k + 1][k] = Fraction(1)
        if k > 0:
            E[k - 1][k] = Fraction(k * (n - k + 1))
    return E, H, F


def verify_equivariant_non_splitting(max_weight: int = 4) -> dict:
    rho_E1 = [
        [Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0)],
    ]
    rho_E2 = [
        [Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(0), Fraction(0), Fraction(0)],
        [Fraction(1), Fraction(0), Fraction(0)],
    ]

    module_results = []
    total_dim = 0
    total_hom_pairs_checked = 0

    for a in range(max_weight + 1):
        Ea, Ha, Fa = sl2_irrep(a)
        Ia = mat_eye(a + 1)
        for b in range(max_weight + 1):
            Eb, Hb, Fb = sl2_irrep(b)
            Ib = mat_eye(b + 1)
            dimM = (a + 1) * (b + 1)
            total_dim += dimM

            E1 = mat_kron(Ea, Ib)
            H1 = mat_kron(Ha, Ib)
            F1 = mat_kron(Fa, Ib)
            E2 = mat_kron(Ia, Eb)
            H2 = mat_kron(Ia, Hb)
            F2 = mat_kron(Ia, Fb)

            # 1. Verify exact sl_2 x sl_2 relations
            assert mat_comm(H1, E1) == mat_scale(Fraction(2), E1)
            assert mat_comm(H1, F1) == mat_scale(Fraction(-2), F1)
            assert mat_comm(E1, F1) == H1
            assert mat_comm(H2, E2) == mat_scale(Fraction(2), E2)
            assert mat_comm(H2, F2) == mat_scale(Fraction(-2), F2)
            assert mat_comm(E2, F2) == H2
            assert mat_is_zero(mat_comm(E1, E2))
            assert mat_is_zero(mat_comm(E2, F1))

            # 2. Verify M = ker(E1) ⊕ im(F1)
            ker_E1 = nullspace_basis(E1)
            im_F1 = colspace_basis(F1)
            dim_ker_E1 = len(ker_E1)
            dim_im_F1 = len(im_F1)
            dim_sum_kerE_imF = span_dim(ker_E1 + im_F1, dimM)
            assert dim_ker_E1 + dim_im_F1 == dimM
            assert dim_sum_kerE_imF == dimM

            # 3. Verify ker(E1 E2) = ker(E1) + ker(E2)
            ker_E2 = nullspace_basis(E2)
            ker_E1E2 = nullspace_basis(mat_mul(E1, E2))
            dim_ker_E1_plus_E2 = span_dim(ker_E1 + ker_E2, dimM)
            assert dim_ker_E1_plus_E2 == len(ker_E1E2)
            assert subspace_in_span(ker_E1E2, ker_E1 + ker_E2, dimM)

            # 4. Exact basis of Hom_n(N, M): matrices J (dimM x 3) with E_k J = J rho_Ek
            # Unknowns: J_{r, c} indexed by r*3 + c, total 3*dimM unknowns
            eqs_J = []
            for Ek, rho_k in ((E1, rho_E1), (E2, rho_E2)):
                for r in range(dimM):
                    for c in range(3):
                        row = [Fraction(0)] * (3 * dimM)
                        for t in range(dimM):
                            if Ek[r][t]:
                                row[t * 3 + c] += Ek[r][t]
                        for t in range(3):
                            if rho_k[t][c]:
                                row[r * 3 + t] -= rho_k[t][c]
                        if any(x != 0 for x in row):
                            eqs_J.append(row)
            if eqs_J:
                hom_NM_vecs = nullspace_basis(eqs_J)
            else:
                hom_NM_vecs = mat_eye(3 * dimM)

            # 5. Exact basis of Hom_n(M, N): matrices P (3 x dimM) with P E_k = rho_Ek P
            # Unknowns: P_{r, c} indexed by r*dimM + c, total 3*dimM unknowns
            eqs_P = []
            for Ek, rho_k in ((E1, rho_E1), (E2, rho_E2)):
                for r in range(3):
                    for c in range(dimM):
                        row = [Fraction(0)] * (3 * dimM)
                        for t in range(dimM):
                            if Ek[t][c]:
                                row[r * dimM + t] += Ek[t][c]
                        for t in range(3):
                            if rho_k[r][t]:
                                row[t * dimM + c] -= rho_k[r][t]
                        if any(x != 0 for x in row):
                            eqs_P.append(row)
            if eqs_P:
                hom_MN_vecs = nullspace_basis(eqs_P)
            else:
                hom_MN_vecs = mat_eye(3 * dimM)

            # 6. Check (P o J)_{0,0} = 0 identically for EVERY pair (J, P) of basis elements!
            # Note: (P o J)_{0,0} = sum_{t=0}^{dimM-1} P_{0,t} * J_{t,0}
            for jv in hom_NM_vecs:
                for pv in hom_MN_vecs:
                    entry_00 = sum((pv[t] * jv[t * 3 + 0] for t in range(dimM)), Fraction(0))
                    assert entry_00 == 0, f"Unexpected nonzero (P o J)_00 = {entry_00} in V_{a} x V_{b}"
                    total_hom_pairs_checked += 1

            module_results.append({
                "weights": [a, b],
                "dim_M": dimM,
                "dim_ker_E1": dim_ker_E1,
                "dim_im_F1": dim_im_F1,
                "dim_ker_E1_E2": len(ker_E1E2),
                "ker_E1E2_eq_sum": True,
                "dim_Hom_n_N_to_M": len(hom_NM_vecs),
                "dim_Hom_n_M_to_N": len(hom_MN_vecs),
                "all_PJ_00_identically_zero": True,
            })

    return {
        "max_highest_weight_tested": max_weight,
        "irreducible_modules_verified": len(module_results),
        "total_module_dimension_covered": total_dim,
        "total_equivariant_basis_pairs_verified": total_hom_pairs_checked,
        "all_split_ker_E1_oplus_im_F1": True,
        "all_satisfy_ker_E1E2_eq_kerE1_plus_kerE2": True,
        "all_retraction_00_entries_identically_zero": True,
        "sample_modules": module_results,
    }


def main():
    t0 = time.perf_counter()
    proof_path = sys.argv[1] if len(sys.argv) > 1 else "lean/mo-443843.lean"
    stmt_path = sys.argv[2] if len(sys.argv) > 2 else "lean/OMAStatements/S_mo_443843.lean"
    out_path = sys.argv[3] if len(sys.argv) > 3 else "reports/verification_report.json"

    hygiene = audit_lean_hygiene(proof_path, stmt_path)
    t1 = time.perf_counter()
    lie_res = verify_lie_algebra_sl2x2()
    t2 = time.perf_counter()
    nmod_res = verify_nmod()
    t3 = time.perf_counter()
    rep_res = verify_equivariant_non_splitting(max_weight=4)
    t4 = time.perf_counter()

    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": "mo-443843",
        "polarity": "disproof",
        "proof_sha256": hygiene["proof_sha256"],
        "statement_sha256": hygiene["statement_sha256"],
        "static_hygiene": hygiene,
        "lie_algebra_verification": lie_res,
        "counterexample_module_verification": nmod_res,
        "representation_obstruction_verification": rep_res,
        "timings_sec": {
            "hygiene": round(t1 - t0, 4),
            "lie_algebra_and_killing": round(t2 - t1, 4),
            "counterexample_nmod": round(t3 - t2, 4),
            "irrep_hom_obstruction": round(t4 - t3, 4),
            "total": round(t4 - t0, 4),
        },
        "all_checks_passed": True,
    }

    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)

    # Print compact summary
    summary = {k: v for k, v in report.items() if k != "representation_obstruction_verification"}
    summary["representation_obstruction_summary"] = {
        k: v for k, v in rep_res.items() if k != "sample_modules"
    }
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
