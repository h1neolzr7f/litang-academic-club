#!/usr/bin/env python3
"""Stage 1: Independent Stdlib-Only Verifier for mo-156682.

Independently verifies:
  1. Static Lean 4 proof hygiene & SHA-256 checksums (zero sorry/axiom/native_decide).
  2. Exact arithmetic of F_17 and SL_5(F_17) (primality, trivial center gcd(5,16)=1, group order & factorization).
  3. Explicit witness x = diag(2, 2, 8, 9, 16) in SL_5(F_17): det = 1, order 8,
     even-permutation conjugator p = P_{(0 2)(1 3)} with p x^2 p^{-1} = x^{-2} = x^6,
     exact 7-class fusion partition of C_8 = <x>, and pairwise distinct traces of x, x^3, x^5, x^7.
  4. Algebraic identities powering the self-contained simplicity proof of SL_5(F_17):
     320 diagPair-to-transvection factorizations, 320 normal-closure transvection conjugations,
     and 64 deterministic SL_5(F_17) double-commutator witnesses yielding W = T_{1,2}(1).
  5. Exhaustive diagonal dimension minimality audit over F_17 for n = 2, 3, 4, 5 (including PSL_4 collapse).
"""
from datetime import datetime, timezone
import hashlib
import itertools
import json
import math
import os
import random
import re
import sys
import time

P = 17
N = 5


def sha256_file(path: str) -> str:
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def strip_lean_comments(src: str) -> str:
    src = re.sub(r"/-.*?-/", "", src, flags=re.S)
    src = re.sub(r"--[^\n]*", "", src)
    return src


def audit_static_hygiene(lean_path: str, stmt_path: str) -> dict:
    raw = open(lean_path, "rb").read()
    text = raw.decode("utf-8")
    code = strip_lean_comments(text)

    forbidden_tokens = [
        "sorry", "admit", "axiom", "native_decide", "unsafe",
        "implemented_by", "extern", "partial",
    ]
    forbidden_counts = {
        tok: len(re.findall(rf"\b{tok}\b", code)) for tok in forbidden_tokens
    }
    assert all(v == 0 for v in forbidden_counts.values()), f"Forbidden tokens found: {forbidden_counts}"

    thm_lemma_count = len(re.findall(r"(?m)^(?:private\s+|local\s+)?(?:theorem|lemma)\b", code))
    def_abbrev_count = len(re.findall(r"(?m)^(?:private\s+|local\s+)?(?:def|abbrev|structure|inductive)\b", code))
    instance_count = len(re.findall(r"(?m)^(?:private\s+|local\s+)?instance\b", code))

    has_solution = bool(re.search(r"theorem\s+OMA\.solution\s*:\s*type_of%\s*@OMA\.S_mo_156682\.main", code))
    assert has_solution, "Missing theorem OMA.solution : type_of% @OMA.S_mo_156682.main"

    stmt_raw = open(stmt_path, "rb").read()
    return {
        "proof_sha256": hashlib.sha256(raw).hexdigest(),
        "statement_sha256": hashlib.sha256(stmt_raw).hexdigest(),
        "static_hygiene": {
            "lines": len(raw.splitlines()),
            "bytes": len(raw),
            "statement_lines": len(stmt_raw.splitlines()),
            "statement_bytes": len(stmt_raw),
            "theorem_and_lemma_count": thm_lemma_count,
            "definition_and_abbrev_count": def_abbrev_count,
            "instance_count": instance_count,
            "forbidden_tokens": forbidden_counts,
            "has_oma_solution_signature": has_solution,
        },
    }


# ---------- Exact Matrix Arithmetic over F_17 ----------

def mat_eye(n: int = N) -> list[list[int]]:
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def mat_diag(entries: list[int]) -> list[list[int]]:
    n = len(entries)
    return [[entries[i] % P if i == j else 0 for j in range(n)] for i in range(n)]


def mat_mul(A: list[list[int]], B: list[list[int]]) -> list[list[int]]:
    n = len(A)
    return [
        [sum(A[i][k] * B[k][j] for k in range(n)) % P for j in range(n)]
        for i in range(n)
    ]


def mat_vec(A: list[list[int]], v: list[int]) -> list[int]:
    n = len(A)
    return [sum(A[i][k] * v[k] for k in range(n)) % P for i in range(n)]


def mat_pow(A: list[list[int]], e: int) -> list[list[int]]:
    n = len(A)
    res = mat_eye(n)
    base = [row[:] for row in A]
    while e > 0:
        if e & 1:
            res = mat_mul(res, base)
        base = mat_mul(base, base)
        e >>= 1
    return res


def mat_trace(A: list[list[int]]) -> int:
    return sum(A[i][i] for i in range(len(A))) % P


def mat_det(A: list[list[int]]) -> int:
    n = len(A)
    M = [[A[i][j] % P for j in range(n)] for i in range(n)]
    det = 1
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        if piv is None:
            return 0
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
            det = (-det) % P
        pv = M[col][col]
        det = (det * pv) % P
        inv_pv = pow(pv, P - 2, P)
        for r in range(col + 1, n):
            if M[r][col] != 0:
                fac = (M[r][col] * inv_pv) % P
                for c in range(col, n):
                    M[r][c] = (M[r][c] - fac * M[col][c]) % P
    return det


def mat_inv(A: list[list[int]]) -> list[list[int]]:
    n = len(A)
    M = [[A[i][j] % P for j in range(n)] + [1 if i == j else 0 for j in range(n)] for i in range(n)]
    for col in range(n):
        piv = None
        for r in range(col, n):
            if M[r][col] != 0:
                piv = r
                break
        assert piv is not None, "Singular matrix over F_17"
        if piv != col:
            M[col], M[piv] = M[piv], M[col]
        inv_pv = pow(M[col][col], P - 2, P)
        M[col] = [(v * inv_pv) % P for v in M[col]]
        for r in range(n):
            if r != col and M[r][col] != 0:
                fac = M[r][col]
                M[r] = [(M[r][c] - fac * M[col][c]) % P for c in range(2 * n)]
    return [row[n:] for row in M]


def transvection(i: int, j: int, c: int, n: int = N) -> list[list[int]]:
    assert i != j
    M = mat_eye(n)
    M[i][j] = c % P
    return M


def diag_pair(i: int, j: int, c: int, n: int = N) -> list[list[int]]:
    assert i != j and c % P != 0
    inv_c = pow(c, P - 2, P)
    entries = [1] * n
    entries[i] = c % P
    entries[j] = inv_c
    return mat_diag(entries)


def perm_matrix(perm: list[int]) -> list[list[int]]:
    """Matches Mathlib Equiv.Perm.permMatrix: entry (i, j) = 1 iff perm i = j?
    In Lean: (σ.permMatrix F) i j = 1 if σ i = j else 0 (toPEquiv).
    Wait: for (σ⁻¹.permMatrix F), entry (i, j) = 1 iff σ⁻¹ i = j iff i = σ j.
    For an involution σ = (0 2)(1 3), σ = σ⁻¹ so both conventions coincide.
    """
    n = len(perm)
    return [[1 if perm[i] == j else 0 for j in range(n)] for i in range(n)]


def perm_sign(perm: list[int]) -> int:
    inv = 0
    n = len(perm)
    for i in range(n):
        for j in range(i + 1, n):
            if perm[i] > perm[j]:
                inv += 1
    return 1 if inv % 2 == 0 else -1


def poly_mul(a: list[int], b: list[int]) -> list[int]:
    res = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            res[i + j] = (res[i + j] + x * y) % P
    return res


def diag_char_poly(diag_entries: list[int]) -> list[int]:
    """Return coefficients [c0, c1, ..., c5] of prod_i (t - d_i) in F_17[t]."""
    poly = [1]
    for d in diag_entries:
        poly = poly_mul(poly, [(-d) % P, 1])
    return poly


def prime_factorization(num: int) -> dict[str, int]:
    factors: dict[str, int] = {}
    d = 2
    rem = num
    while d * d <= rem:
        while rem % d == 0:
            factors[str(d)] = factors.get(str(d), 0) + 1
            rem //= d
        d += 1 if d == 2 else 2
    if rem > 1:
        factors[str(rem)] = factors.get(str(rem), 0) + 1
    return factors


def verify_group_and_witness() -> dict:
    # 1. Field & Center checks
    is_prime_17 = all(P % d != 0 for d in range(2, int(math.isqrt(P)) + 1))
    assert is_prime_17
    fifth_roots = [c for c in range(P) if pow(c, 5, P) == 1]
    assert fifth_roots == [1], f"Unexpected 5th roots in F_17: {fifth_roots}"
    assert math.gcd(5, P - 1) == 1

    # |SL_5(F_17)| = (1/16) * prod_{k=0}^4 (17^5 - 17^k)
    gl5_order = 1
    for k in range(5):
        gl5_order *= (P**5 - P**k)
    assert gl5_order % (P - 1) == 0
    sl5_order = gl5_order // (P - 1)
    facs = prime_factorization(sl5_order)
    v2_order = facs["2"]

    # 2. Witness x = diag(2, 2, 8, 9, 16)
    x_diag = [2, 2, 8, 9, 16]
    x_mat = mat_diag(x_diag)
    assert mat_det(x_mat) == 1

    powers_info = []
    for k in range(8):
        xk = mat_pow(x_mat, k)
        diag_k = [xk[i][i] for i in range(5)]
        assert xk == mat_diag(diag_k)
        assert mat_det(xk) == 1
        if k > 0:
            assert xk != mat_eye(5), f"x^{k} unexpectedly equals identity"
        powers_info.append({
            "k": k,
            "diagonal": diag_k,
            "eigenvalue_multiset": sorted(diag_k),
            "trace_mod_17": mat_trace(xk),
            "char_poly_coeffs_low_to_high": diag_char_poly(diag_k),
        })
    assert mat_pow(x_mat, 8) == mat_eye(5)

    # 3. Conjugator p = P_{(0 2)(1 3)} in SL_5(F_17)
    sigma = [2, 3, 0, 1, 4]
    assert perm_sign(sigma) == 1
    p_mat = perm_matrix(sigma)
    assert mat_det(p_mat) == 1
    assert mat_mul(p_mat, p_mat) == mat_eye(5)
    p_inv = mat_inv(p_mat)
    assert p_inv == p_mat

    x2 = mat_pow(x_mat, 2)
    x6 = mat_pow(x_mat, 6)
    assert mat_inv(x2) == x6
    assert mat_mul(mat_mul(p_mat, x2), p_inv) == x6

    # 4. Exact G-conjugacy partition of C_8 = <x>
    # Because every diagonal matrix y in SL_5(F_17) commutes with the diagonal torus T = (F_17^*)^5
    # and det(T) = F_17^*, GL_5-conjugacy coincides with SL_5-conjugacy on diagonal matrices,
    # which in turn coincides with equality of eigenvalue multisets.
    classes_map: dict[tuple[int, ...], list[int]] = {}
    for info in powers_info:
        key = tuple(info["eigenvalue_multiset"])
        classes_map.setdefault(key, []).append(info["k"])
    fusion_partition = sorted(classes_map.values(), key=lambda cls: cls[0])
    assert fusion_partition == [[0], [1], [2, 6], [3], [4], [5], [7]]

    odd_traces = {k: powers_info[k]["trace_mod_17"] for k in (1, 3, 5, 7)}
    assert odd_traces == {1: 3, 3: 15, 5: 12, 7: 0}
    assert len(set(odd_traces.values())) == 4

    # Automorphism groups induced by G on <x> and <x^2>
    aut_C8 = [k for k in (1, 3, 5, 7) if powers_info[k]["eigenvalue_multiset"] == powers_info[1]["eigenvalue_multiset"]]
    aut_C4 = [k for k in (1, 3) if powers_info[(2 * k) % 8]["eigenvalue_multiset"] == powers_info[2]["eigenvalue_multiset"]]
    assert aut_C8 == [1]
    assert aut_C4 == [1, 3]

    return {
        "field_prime": P,
        "dimension": N,
        "gcd_n_q_minus_1": math.gcd(N, P - 1),
        "fifth_roots_of_unity_in_F17": fifth_roots,
        "trivial_center_sl5_equals_psl5": True,
        "sl5_order": sl5_order,
        "sl5_order_str": str(sl5_order),
        "sl5_order_prime_factorization": facs,
        "sylow_2_exponent": v2_order,
        "sylow_2_order": 2**v2_order,
        "witness_diagonal": x_diag,
        "witness_det": 1,
        "witness_order": 8,
        "conjugator_permutation": sigma,
        "conjugator_sign": 1,
        "conjugator_det": 1,
        "conjugator_order": 2,
        "x2_conjugate_to_x6_verified": True,
        "odd_power_traces_mod_17": odd_traces,
        "odd_power_traces_all_distinct": True,
        "c8_fusion_partition_exponents": fusion_partition,
        "c8_conjugacy_class_count": len(fusion_partition),
        "aut_G_C8_order": len(aut_C8),
        "aut_G_C4_order": len(aut_C4),
        "c8_powers_table": powers_info,
    }


def verify_simplicity_identities() -> dict:
    # 1. diagPair_eq_transvections: all 20 ordered (i, j) x 16 scalars c in F_17^* = 320 cases
    dp_checks = 0
    for i in range(N):
        for j in range(N):
            if i == j:
                continue
            for c in range(1, P):
                inv_c = pow(c, P - 2, P)
                lhs = diag_pair(i, j, c)
                w_c = mat_mul(mat_mul(transvection(i, j, c), transvection(j, i, (-inv_c) % P)), transvection(i, j, c))
                w_m1 = mat_mul(mat_mul(transvection(i, j, (-1) % P), transvection(j, i, 1)), transvection(i, j, (-1) % P))
                rhs = mat_mul(w_c, w_m1)
                assert lhs == rhs
                dp_checks += 1
    assert dp_checks == 320

    # 2. all_transvections_of_T12: scaling by diagPair 1 0 c + A_5 even-permutation conjugation = 320 cases
    t12_1 = transvection(1, 2, 1)
    scaling_checks = 0
    for c in range(1, P):
        D = diag_pair(1, 0, c)
        conj = mat_mul(mat_mul(D, t12_1), mat_inv(D))
        assert conj == transvection(1, 2, c)
        scaling_checks += 1
    assert scaling_checks == 16

    all_trans_checks = 0
    for i in range(N):
        for j in range(N):
            if i == j:
                continue
            # Build even permutation sigma with sigma(1) = i, sigma(2) = j
            rem = [k for k in range(N) if k not in (i, j)]
            sigma = [None] * N
            sigma[1] = i
            sigma[2] = j
            sigma[0], sigma[3], sigma[4] = rem[0], rem[1], rem[2]
            if perm_sign(sigma) == -1:
                sigma[0], sigma[3] = sigma[3], sigma[0]
            assert perm_sign(sigma) == 1 and sigma[1] == i and sigma[2] == j
            # Inverse permutation matrix matching Lean's P = σ⁻¹.permMatrix F
            inv_sigma = [0] * N
            for idx, val in enumerate(sigma):
                inv_sigma[val] = idx
            P_mat = perm_matrix(inv_sigma)
            assert mat_det(P_mat) == 1
            P_inv = mat_inv(P_mat)
            for c in range(1, P):
                conj = mat_mul(mat_mul(P_mat, transvection(1, 2, c)), P_inv)
                assert conj == transvection(i, j, c)
                all_trans_checks += 1
    assert all_trans_checks == 320

    # 3. T12_mem_of_ne_bot double-commutator identity on 64 deterministic matrices A' in SL_5(F_17) with A' e0 = e1
    rng = random.Random(156682)
    T02 = transvection(0, 2, 1)
    T02_inv = transvection(0, 2, P - 1)
    T10 = transvection(1, 0, 1)
    T10_inv = transvection(1, 0, P - 1)
    e0 = [1, 0, 0, 0, 0]
    e1 = [0, 1, 0, 0, 0]
    comm_checks = 0
    while comm_checks < 64:
        # Column 0 fixed to e1; remaining 4 columns random over F_17
        M = [[0] * N for _ in range(N)]
        for r in range(N):
            M[r][0] = 1 if r == 1 else 0
            for c in range(1, N):
                M[r][c] = rng.randrange(P)
        d = mat_det(M)
        if d == 0:
            continue
        inv_d = pow(d, P - 2, P)
        for r in range(N):
            M[r][4] = (M[r][4] * inv_d) % P
        assert mat_det(M) == 1
        assert mat_vec(M, e0) == e1
        M_inv = mat_inv(M)
        assert mat_vec(M_inv, e1) == e0

        U = mat_mul(mat_mul(mat_mul(M, T02), M_inv), T02_inv)
        assert mat_vec(U, e1) == e1
        U_inv = mat_inv(U)
        assert U_inv[0] == [1, 0, 1, 0, 0]

        W = mat_mul(mat_mul(mat_mul(U, T10), U_inv), T10_inv)
        assert W == t12_1
        comm_checks += 1

    return {
        "diagPair_transvection_identities_verified": dp_checks,
        "transvection_scaling_checks_verified": scaling_checks,
        "a5_conjugation_transvections_verified": all_trans_checks,
        "double_commutator_sl5_matrices_verified": comm_checks,
        "all_simplicity_identities_passed": True,
    }


def verify_dimension_minimality() -> dict:
    roots8 = [pow(2, k, P) for k in range(8)]
    Z4 = [1, 4, 16, 13]
    summary = {}
    for n in (2, 3, 4, 5):
        total_multisets = 0
        sl_witnesses = []
        psl_surviving = 0
        for comb in itertools.combinations_with_replacement(roots8, n):
            total_multisets += 1
            prod = 1
            for v in comb:
                prod = (prod * v) % P
            if prod != 1:
                continue
            if not any(pow(v, 4, P) != 1 for v in comb):
                continue
            sq = sorted(pow(v, 2, P) for v in comb)
            invsq = sorted(pow(v, 6, P) for v in comb)
            if sq != invsq:
                continue
            s1 = sorted(comb)
            if any(sorted(pow(v, k, P) for v in comb) == s1 for k in (3, 5, 7)):
                continue
            sl_witnesses.append(list(comb))
            # Check center quotient PSL_n(F_17)
            center = [c for c in range(1, P) if pow(c, n, P) == 1]
            collapses = False
            for k in (3, 5, 7):
                sk = [pow(v, k, P) for v in comb]
                for z in center:
                    if sorted((z * v) % P for v in sk) == s1:
                        collapses = True
                        break
                if collapses:
                    break
            if not collapses:
                psl_surviving += 1
        summary[f"n={n}"] = {
            "dimension": n,
            "center_order": math.gcd(n, P - 1),
            "multisets_checked": total_multisets,
            "sl_n_diagonal_witnesses": len(sl_witnesses),
            "psl_n_surviving_witnesses": psl_surviving,
            "sample_witnesses": sl_witnesses[:4],
        }
    assert summary["n=2"]["sl_n_diagonal_witnesses"] == 0
    assert summary["n=3"]["sl_n_diagonal_witnesses"] == 0
    assert summary["n=4"]["sl_n_diagonal_witnesses"] == 4
    assert summary["n=4"]["psl_n_surviving_witnesses"] == 0
    assert summary["n=5"]["sl_n_diagonal_witnesses"] == 12
    assert summary["n=5"]["psl_n_surviving_witnesses"] == 12
    return summary


def main():
    t0 = time.perf_counter()
    if len(sys.argv) < 4:
        print(f"Usage: {sys.argv[0]} <proof.lean> <statement.lean> <out.json>", file=sys.stderr)
        sys.exit(2)
    lean_path, stmt_path, out_path = sys.argv[1], sys.argv[2], sys.argv[3]

    hygiene = audit_static_hygiene(lean_path, stmt_path)
    group_verif = verify_group_and_witness()
    simp_verif = verify_simplicity_identities()
    min_verif = verify_dimension_minimality()
    elapsed = round(time.perf_counter() - t0, 4)

    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": "mo-156682",
        "proof_sha256": hygiene["proof_sha256"],
        "statement_sha256": hygiene["statement_sha256"],
        "elapsed_seconds": elapsed,
        "all_checks_passed": True,
        "static_hygiene": hygiene["static_hygiene"],
        "group_and_fusion_verification": group_verif,
        "simplicity_identities_verification": simp_verif,
        "diagonal_dimension_minimality_F17": min_verif,
    }
    os.makedirs(os.path.dirname(out_path) or ".", exist_ok=True)
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(f"[STAGE 1 OK] Verified mo-156682 in {elapsed:.4f}s -> {out_path}")
    print(f"  Proof SHA-256:     {report['proof_sha256']}")
    print(f"  Statement SHA-256: {report['statement_sha256']}")
    print(f"  Lines / Bytes:     {report['static_hygiene']['lines']} lines / {report['static_hygiene']['bytes']} bytes")
    print(f"  |SL_5(F_17)|:      {group_verif['sl5_order']} (v_2 = {group_verif['sylow_2_exponent']})")
    print(f"  C_8 fusion:        {group_verif['c8_fusion_partition_exponents']} (odd traces: {group_verif['odd_power_traces_mod_17']})")
    print(f"  Simplicity checks: 320 diagPair + 320 A_5 transvections + 64 double-commutators PASS")
    print(f"  Minimality (F_17): n=2:0, n=3:0, n=4:4(SL)/0(PSL), n=5:12(SL=PSL)")


if __name__ == "__main__":
    main()
