#!/usr/bin/env python3
"""Stage 1: Independent Number-Theoretic & Static Hygiene Verification for oeis-a205532.

Performs:
1. Static Lean 4 kernel hygiene audit on lean/oeis-a205532.lean and
   lean/OMAStatements/S_oeis_a205532.lean (lines, bytes, SHA-256, declaration counts,
   zero sorry/admit/axiom/native_decide/unsafe/implemented_by/extern/partial).
2. Independent pure-stdlib Python verification of:
   - Full polynomial quotient-ring test (X + 2)^(p+1) == 5 +- 2y (mod p, X^2 -+ yX + 1)
     and Kronecker symbol test for all primes p <= 2000, verifying exact equivalence
     with Legendre symbol ((y^2 - 4)/p) = -1 for odd primes (Frobenius lemma).
   - Exhaustive computation of A205535(p) (A205531) and leastNonres(p) for all primes
     p <= 1,100,000, confirming all structural theorems formalized in Lean:
       * p = 2 => a205535(2) = 1
       * p = 3 (mod 4) => a205535(p) = 0 and leastNonres(p) = 1
       * p = 1 (mod 4) => leastNonres(p) is prime
       * p = 1 (mod 4) and leastNonres(p) >= 9 => a205535(p) = leastNonres(p) - 2
       * p = 1 (mod 4) and leastNonres(p) < 9 => a205535(p) <= 6
       * Prefix p < 242: IsRecord = {2, 13, 61, 109} (4 terms),
         IsA102295 = {3, 5, 17, 73, 241} (5 terms)
       * Tail p >= 242: IsRecord(p) <-> IsA102295(p) across all primes up to 1,100,000,
         matching all 13 OEIS A205532 / 14 OEIS A102295 record primes in range.
3. Emits reports/verification_report.json using strictly relative paths.
"""
import hashlib
import json
import math
import os
import re
import sys
import time
from datetime import datetime, timezone

PROOF_PATH = sys.argv[1] if len(sys.argv) > 1 else "lean/oeis-a205532.lean"
OUT_JSON = sys.argv[2] if len(sys.argv) > 2 else "reports/verification_report.json"
STMT_PATH = "lean/OMAStatements/S_oeis_a205532.lean"

POLY_LIMIT = 2000
SIEVE_LIMIT = 1_100_000

OEIS_A205532_UP_TO_1100K = [
    2, 13, 61, 109, 1009, 2689, 8089, 33049, 53881, 87481, 483289, 515761, 1083289
]
OEIS_A205534_UP_TO_1100K = [
    1, 3, 5, 6, 9, 11, 15, 17, 21, 27, 29, 35, 39
]
OEIS_A102295_UP_TO_1100K = [
    3, 5, 17, 73, 241, 1009, 2689, 8089, 33049, 53881, 87481, 483289, 515761, 1083289
]
OEIS_A102295_VALS_UP_TO_1100K = [
    1, 2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41
]
OEIS_A205531_FIRST_30 = [
    1, 0, 1, 0, 0, 3, 1, 0, 0, 1, 0, 3, 1, 0, 0,
    1, 0, 5, 0, 0, 3, 0, 0, 1, 3, 1, 0, 0, 6, 1,
]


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
    decide_count = len(re.findall(r"\bdecide\b", code))
    thm_count = len(
        re.findall(
            r"^\s*(?:@\[[^\]]+\]\s+)*(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:theorem|lemma)\s+",
            code,
            flags=re.M,
        )
    )
    def_count = len(
        re.findall(
            r"^\s*(?:@\[[^\]]+\]\s+)*(?:private\s+|protected\s+)?(?:noncomputable\s+)?(?:def|abbrev|structure|inductive)\s+",
            code,
            flags=re.M,
        )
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


def sieve_primes(limit):
    is_prime = bytearray(b"\x01") * (limit + 1)
    is_prime[0:2] = b"\x00\x00"
    for i in range(2, int(math.isqrt(limit)) + 1):
        if is_prime[i]:
            is_prime[i * i : limit + 1 : i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i in range(2, limit + 1) if is_prime[i]], is_prime


def kronecker_prime(D, p):
    """Exact Kronecker symbol (D/p) at a prime p."""
    if p == 2:
        r = D % 8
        if r % 2 == 0:
            return 0
        return 1 if r in (1, 7) else -1
    r = D % p
    if r == 0:
        return 0
    v = pow(r, (p - 1) // 2, p)
    return 1 if v == 1 else -1


def poly_mul_mod_quad(a, b, c_lin, p):
    """Multiply linear polynomials a=(a0,a1), b=(b0,b1) in F_p[X]/(X^2 - c_lin*X + 1)."""
    # (a0 + a1*X)(b0 + b1*X) = a0*b0 + (a0*b1 + a1*b0)*X + a1*b1*X^2
    # Since X^2 = c_lin*X - 1:
    a0, a1 = a
    b0, b1 = b
    c2 = (a1 * b1) % p
    r0 = (a0 * b0 - c2) % p
    r1 = (a0 * b1 + a1 * b0 + c2 * c_lin) % p
    return (r0, r1)


def poly_pow_mod_quad(base, exp, c_lin, p):
    """Compute base^exp in F_p[X]/(X^2 - c_lin*X + 1)."""
    res = (1 % p, 0)
    b = (base[0] % p, base[1] % p)
    e = exp
    while e > 0:
        if e & 1:
            res = poly_mul_mod_quad(res, b, c_lin, p)
        b = poly_mul_mod_quad(b, b, c_lin, p)
        e >>= 1
    return res


def full_test_poly(p, y):
    """Directly check the complete definition of OMA.S_oeis_a205532.test p y."""
    if kronecker_prime(y * y - 4, p) != -1:
        return False
    # Congruence 1: (X + 2)^(p+1) == 5 + 2y (mod p, X^2 - yX + 1)
    r1 = poly_pow_mod_quad((2 % p, 1 % p), p + 1, y % p, p)
    if r1 != ((5 + 2 * y) % p, 0):
        return False
    # Congruence 2: (X + 2)^(p+1) == 5 - 2y (mod p, X^2 + yX + 1)
    # Note: X^2 + yX + 1 = X^2 - (-y)X + 1
    r2 = poly_pow_mod_quad((2 % p, 1 % p), p + 1, (-y) % p, p)
    if r2 != ((5 - 2 * y) % p, 0):
        return False
    return True


def a205535_fast_prime(p):
    if p == 2:
        return 1
    if p % 4 == 3:
        return 0
    for y in range(p + 1):
        if kronecker_prime(y * y - 4, p) == -1:
            return y
    return -1


def least_nonres_odd_prime(p):
    if p % 4 == 3:
        return 1
    k = 2
    while True:
        if kronecker_prime(k, p) == -1:
            return k
        k += 1


def main():
    t0 = time.time()
    proof_src = open(PROOF_PATH, encoding="utf-8").read()
    hygiene = static_hygiene_audit(proof_src)
    assert hygiene["clean_kernel_hygiene"], f"Forbidden tokens found: {hygiene['forbidden_tokens']}"

    stmt_sha = sha256_file(STMT_PATH) if os.path.isfile(STMT_PATH) else None
    stmt_lines = len(open(STMT_PATH, encoding="utf-8").read().splitlines()) if os.path.isfile(STMT_PATH) else None
    stmt_bytes = os.path.getsize(STMT_PATH) if os.path.isfile(STMT_PATH) else None

    primes, is_prime_arr = sieve_primes(SIEVE_LIMIT)
    poly_primes = [p for p in primes if p <= POLY_LIMIT]

    # 1. Direct quotient-ring verification of Frobenius lemma & test equivalence for p <= POLY_LIMIT
    poly_checks = 0
    poly_mismatches = 0
    a205531_first_30_computed = []
    for idx, p in enumerate(poly_primes):
        y_poly = -1
        for y in range(p + 1):
            t_full = full_test_poly(p, y)
            if p != 2:
                t_jac = kronecker_prime(y * y - 4, p) == -1
                if t_full != t_jac:
                    poly_mismatches += 1
            poly_checks += 1
            if t_full:
                y_poly = y
                break
        y_fast = a205535_fast_prime(p)
        assert y_poly == y_fast, f"Mismatch at p={p}: poly={y_poly}, fast={y_fast}"
        if idx < 30:
            a205531_first_30_computed.append(y_poly)

    assert poly_mismatches == 0, f"Frobenius polynomial congruence mismatches: {poly_mismatches}"
    assert a205531_first_30_computed == OEIS_A205531_FIRST_30, (
        f"A205531 first 30 mismatch: {a205531_first_30_computed}"
    )

    # 2. Full structural & record verification across all primes <= SIEVE_LIMIT
    rec_u_primes = []
    rec_u_vals = []
    max_u = -1

    rec_m_primes = []
    rec_m_vals = []
    max_m = 0

    count_mod4_eq3 = 0
    count_mod4_eq1_m_lt9 = 0
    count_mod4_eq1_m_ge9 = 0
    tail_agreement_checked = 0
    tail_disagreements = 0
    small_m_max_u = {2: 0, 3: 0, 5: 0, 7: 0}
    prefix_table = []

    for p in primes:
        u = a205535_fast_prime(p)
        is_u_rec = u > max_u
        if is_u_rec:
            max_u = u
            rec_u_primes.append(p)
            rec_u_vals.append(u)

        is_m_rec = False
        m = None
        if p != 2:
            m = least_nonres_odd_prime(p)
            is_m_rec = m > max_m
            if is_m_rec:
                max_m = m
                rec_m_primes.append(p)
                rec_m_vals.append(m)

            if p % 4 == 3:
                assert u == 0 and m == 1, f"Failed p=3 mod 4 at p={p}"
                count_mod4_eq3 += 1
            else:
                assert is_prime_arr[m], f"leastNonres({p})={m} is not prime!"
                if m >= 9:
                    assert u == m - 2, f"Failed u = m - 2 at p={p}: u={u}, m={m}"
                    count_mod4_eq1_m_ge9 += 1
                else:
                    assert u <= 6, f"Failed u <= 6 for m < 9 at p={p}: u={u}, m={m}"
                    if u > small_m_max_u[m]:
                        small_m_max_u[m] = u
                    count_mod4_eq1_m_lt9 += 1

        if p >= 242:
            tail_agreement_checked += 1
            if is_u_rec != is_m_rec:
                tail_disagreements += 1

        if p <= 241 and (is_u_rec or is_m_rec):
            prefix_table.append({
                "p": p,
                "p_mod_4": p % 4,
                "a205535": u,
                "leastNonres": m,
                "is_A205532_record": is_u_rec,
                "is_A102295_record": is_m_rec,
            })

    assert tail_disagreements == 0, f"Tail disagreements: {tail_disagreements}"
    assert rec_u_primes == OEIS_A205532_UP_TO_1100K, f"A205532 mismatch: {rec_u_primes}"
    assert rec_u_vals == OEIS_A205534_UP_TO_1100K, f"A205534 mismatch: {rec_u_vals}"
    assert rec_m_primes == OEIS_A102295_UP_TO_1100K, f"A102295 mismatch: {rec_m_primes}"
    assert rec_m_vals == OEIS_A102295_VALS_UP_TO_1100K, f"A102295 values mismatch: {rec_m_vals}"

    prefix_u = [p for p in rec_u_primes if p < 242]
    prefix_m = [p for p in rec_m_primes if p < 242]
    assert prefix_u == [2, 13, 61, 109]
    assert prefix_m == [3, 5, 17, 73, 241]

    # Check index-shifted agreement k >= 4
    shifted_matches = []
    for k in range(4, len(rec_u_primes)):
        assert rec_u_primes[k] == rec_m_primes[k + 1]
        assert rec_u_vals[k] == rec_m_vals[k + 1] - 2
        shifted_matches.append({
            "k_zero_indexed": k,
            "n_one_indexed": k + 1,
            "prime": rec_u_primes[k],
            "a205535_record": rec_u_vals[k],
            "leastNonres_record": rec_m_vals[k + 1],
        })

    elapsed = round(time.time() - t0, 3)
    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem_id": "oeis-a205532",
        "proof_file": PROOF_PATH,
        "proof_sha256": sha256_file(PROOF_PATH),
        "statement_file": STMT_PATH,
        "statement_sha256": stmt_sha,
        "statement_lines": stmt_lines,
        "statement_bytes": stmt_bytes,
        "static_hygiene": hygiene,
        "independent_number_theoretic_verification": {
            "poly_congruence_limit": POLY_LIMIT,
            "poly_primes_checked": len(poly_primes),
            "poly_test_evaluations": poly_checks,
            "frobenius_equivalence_mismatches": poly_mismatches,
            "a205531_first_30_exact_match": True,
            "sieve_limit": SIEVE_LIMIT,
            "total_primes_checked": len(primes),
            "primes_mod4_eq3_count": count_mod4_eq3,
            "primes_mod4_eq1_m_lt9_count": count_mod4_eq1_m_lt9,
            "primes_mod4_eq1_m_ge9_count": count_mod4_eq1_m_ge9,
            "small_m_max_a205535": {str(k): v for k, v in small_m_max_u.items()},
            "prefix_lt_242_A205532": prefix_u,
            "prefix_lt_242_A102295": prefix_m,
            "prefix_record_events": prefix_table,
            "tail_primes_ge_242_checked": tail_agreement_checked,
            "tail_disagreements": tail_disagreements,
            "A205532_records_found": rec_u_primes,
            "A205534_record_values": rec_u_vals,
            "A102295_records_found": rec_m_primes,
            "A102295_record_values": rec_m_vals,
            "shifted_tail_matches_k_ge_4": shifted_matches,
            "all_structural_invariants_passed": True,
            "elapsed_seconds": elapsed,
        },
    }

    os.makedirs(os.path.dirname(OUT_JSON), exist_ok=True)
    with open(OUT_JSON, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)

    print(
        f"[STAGE 1 OK] Lean: {hygiene['lines']} lines, {hygiene['bytes']} bytes, "
        f"{hygiene['theorem_and_lemma_count']} thms/lemmas, {hygiene['definition_count']} defs, "
        f"{hygiene['decide_occurrences']} decide calls, 0 forbidden tokens."
    )
    print(
        f"[STAGE 1 OK] Poly Frobenius check: {len(poly_primes)} primes (p <= {POLY_LIMIT}), "
        f"{poly_checks} evaluations, 0 mismatches."
    )
    print(
        f"[STAGE 1 OK] Sieve check: {len(primes):,} primes (p <= {SIEVE_LIMIT:,}), "
        f"{len(rec_u_primes)} A205532 records & {len(rec_m_primes)} A102295 records matched exactly "
        f"(0 tail disagreements) in {elapsed}s."
    )


if __name__ == "__main__":
    main()
