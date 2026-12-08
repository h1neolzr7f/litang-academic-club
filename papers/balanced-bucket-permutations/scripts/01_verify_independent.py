#!/usr/bin/env python3
"""Stage 1: Independent Python Verifier (stdlib only) for mo-110769.

Shares zero code with the Lean 4 formalization. Performs:
  1. Static Lean hygiene audit (lines, bytes, SHA-256, theorem/lemma/def counts,
     zero forbidden tokens: sorry, admit, axiom, native_decide, unsafe, implemented_by).
  2. Independent exact rational arithmetic verification (fractions.Fraction):
     - Part 2a (32 buckets, 1024 rows, gap > 2): biased p=2/3 level-2 Bessel bound
       4 * (1024 * 1036/59049 - (1024 * 3/8)^2 / (32 * 465)) > 32, plus exact
       verification of sum_{k=0}^{31} C(k,2)*(1/3)^k < 3/8 and
       sum_{k=0}^{31} C(k,2)*(1/9)^k >= 1036/59049.
     - Part 2b (32 buckets, 1024 rows, <= 3 deletions, gap > 1): exact finite
       threshold identities (32*32=1024, 31*33+1=1024, 30*35=1050>1024,
       29*36=1044>1024, 32+2+1+1+1=37 > 36).
     - Part 3 (general asymptotic lower bound): exact values of c(t) = 2^t (t!)^2/(2t+1)!
       and diagonal polynomial integral identities int_0^1 (2x(1-x))^t dx = c(t) for t=0..5.
     - Part 4 (840-row obstruction): exact Beta integral int_0^1 x^a(1-x)^b dx = a!b!/(a+b+1)!
       for 0 <= a, b <= 6 (highlighting a=b=3 => 1/140), divisibility 840 / k in {210,168,140,120}
       for k in {4,5,6,7}, and rank obstruction C(31,3) = 4495 > 840.
     - Part 5 (two opposite orderings): exhaustive verification of gap <= 1 over
       all 2^n - 1 nonempty subsets for every n = 1, ..., 10.
"""
import hashlib
import json
import math
import os
import re
import sys
import time
from datetime import datetime, timezone
from fractions import Fraction


def strip_lean_comments(src: str) -> str:
    # Remove block comments /- ... -/ (non-nested) and line comments -- ...
    no_block = re.sub(r"/-.*?-/", "", src, flags=re.S)
    return "\n".join(line.split("--", 1)[0] for line in no_block.splitlines())


def static_hygiene_audit(lean_path: str) -> dict:
    raw = open(lean_path, "rb").read()
    src = raw.decode("utf-8")
    lines = src.splitlines()
    code_only = strip_lean_comments(src)

    forbidden_patterns = {
        "sorry": r"\bsorry\b",
        "admit": r"\badmit\b",
        "axiom": r"^\s*(private\s+)?axiom\b",
        "native_decide": r"\bnative_decide\b",
        "unsafe": r"\bunsafe\b",
        "implemented_by": r"\bimplemented_by\b",
    }
    forbidden_hits = {}
    for name, pat in forbidden_patterns.items():
        hits = re.findall(pat, code_only, flags=re.M)
        forbidden_hits[name] = len(hits)

    thm_lemma_count = len(re.findall(r"^\s*(private\s+)?(theorem|lemma)\s+", code_only, flags=re.M))
    def_count = len(re.findall(r"^\s*(private\s+)?(noncomputable\s+)?(def|abbrev)\s+", code_only, flags=re.M))

    assert all(v == 0 for v in forbidden_hits.values()), f"Forbidden Lean tokens found: {forbidden_hits}"
    assert "theorem OMA.solution" in code_only, "Missing OMA.solution"

    return {
        "lines": len(lines),
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "theorem_and_lemma_count": thm_lemma_count,
        "definition_count": def_count,
        "forbidden_token_hits": forbidden_hits,
        "hygiene_passed": all(v == 0 for v in forbidden_hits.values()),
    }


def exact_poly_integral_01(coeffs: list[Fraction]) -> Fraction:
    """Exact integral of sum_k coeffs[k] x^k over [0, 1]."""
    return sum(c / Fraction(k + 1) for k, c in enumerate(coeffs))


def verify_part2a_biased_bessel() -> dict:
    """Independent exact rational verification of Hole 1 (32 buckets, 1024 rows, gap > 2)."""
    s_third = sum(Fraction(math.comb(k, 2)) * Fraction(1, 3) ** k for k in range(32))
    closed_third = Fraction(3, 8) - Fraction(1, 3) ** 32 * (
        12 * math.comb(32, 2) + 6 * 32 + 3
    ) / Fraction(8)
    assert s_third == closed_third, "Closed form mismatch for sum C(k,2)(1/3)^k"
    assert s_third < Fraction(3, 8)

    s_ninth_4terms = sum(Fraction(math.comb(k, 2)) * Fraction(1, 9) ** k for k in (2, 3, 4, 5))
    assert s_ninth_4terms == Fraction(1036, 59049)

    s_ninth_full = sum(Fraction(math.comb(k, 2)) * Fraction(1, 9) ** k for k in range(32))
    assert s_ninth_full >= s_ninth_4terms

    num_pairs = 32 * math.comb(31, 2)
    assert num_pairs == 14880

    s1_upper = Fraction(1024) * Fraction(3, 8)
    assert s1_upper == Fraction(384)

    s2_lower = Fraction(1024) * Fraction(1036, 59049)
    bessel_lhs_lower = Fraction(4) * (s2_lower - (s1_upper ** 2) / Fraction(num_pairs))
    margin = bessel_lhs_lower - Fraction(32)
    assert margin > 0, f"Expected > 32, got {bessel_lhs_lower}"

    # Also verify exact biased character inner products at p = 2/3
    p = Fraction(2, 3)
    q = Fraction(1, 3)
    ez = p * Fraction(1, 3) + q * Fraction(-2, 3)
    ez2 = p * Fraction(1, 3) ** 2 + q * Fraction(-2, 3) ** 2
    assert ez == 0
    assert ez2 == Fraction(2, 9)
    assert ez2 ** 2 == Fraction(4, 81)
    assert Fraction(1) / (ez2 ** 2) == Fraction(81, 4)

    return {
        "index_set_size_32_times_C31_2": num_pairs,
        "S1_upper_bound": str(s1_upper),
        "sum_choose2_one_ninth_4terms": str(s_ninth_4terms),
        "S2_lower_bound": str(s2_lower),
        "bessel_lower_bound_exact": str(bessel_lhs_lower),
        "bessel_lower_bound_float": round(float(bessel_lhs_lower), 6),
        "popoviciu_upper_bound": 32,
        "contradiction_margin_exact": str(margin),
        "contradiction_margin_float": round(float(margin), 6),
        "passed": True,
    }


def verify_part2b_three_deletions() -> dict:
    """Independent arithmetic check of Hole 2 (32 buckets, 1024 rows, <= 3 deletions)."""
    assert 32 * 32 == 1024
    assert 31 * 33 + 1 == 1024
    assert 30 * 35 == 1050 and 1050 > 1024
    assert 29 * 36 == 1044 and 1044 > 1024
    # In contradiction_of_balanced:
    # For |S|=30, winSet <= 35 implies 32 + |pos01(x,w)| + |pos01(y,w)| + |pos012(x,y,w)| <= 35
    # => s is injective (hence bijective on Fin 32), and pos012(x,y,w)=0 if w in {s(x), s(y)}.
    # For row 0 with (a,b,w) at ranks (0,1,2) and s(x)=w with x not in {a,b}:
    # S = univ \ {x,a,b} has |S|=29, winSet(S,w) >= 32 + 2 + 1 + 1 + 1 = 37 > 36!
    lower_3del = 32 + 2 + 1 + 1 + 1
    upper_3del = 36
    assert lower_3del == 37 and lower_3del > upper_3del
    return {
        "zero_del_exact_wins": 32,
        "one_del_decomposition": "31 * 33 + 1 = 1024 (unique excess +1)",
        "two_del_upper_bound": 35,
        "three_del_upper_bound": upper_3del,
        "three_del_disjoint_lower_bound": lower_3del,
        "contradiction": "37 <= winSet(S, w) <= 36",
        "passed": True,
    }


def verify_part3_gram_beta() -> dict:
    """Independent exact polynomial integration of diagPoly and c(t) for t = 0..5."""
    c_values = {}
    for t in range(6):
        # Expand (2x(1-x))^t = 2^t * sum_{j=0}^t (-1)^j C(t,j) x^{t+j}
        coeffs = [Fraction(0)] * (2 * t + 1)
        for j in range(t + 1):
            coeffs[t + j] += Fraction(2 ** t) * Fraction((-1) ** j * math.comb(t, j))
        int_val = exact_poly_integral_01(coeffs)
        ct = Fraction((2 ** t) * (math.factorial(t) ** 2), math.factorial(2 * t + 1))
        assert int_val == ct, f"Mismatch for t={t}: {int_val} vs {ct}"
        c_values[f"t={t}"] = str(ct)
    return {
        "c_t_exact_values": c_values,
        "constant_check_9_16_gt_2_16": Fraction(9, 16) > Fraction(2, 16),
        "passed": True,
    }


def verify_part4_840_obstruction() -> dict:
    """Independent verification of Beta integrals, 840 divisibility, and C(31,3) > 840."""
    # Verify int_0^1 x^a (1-x)^b dx = a!b! / (a+b+1)! for all 0 <= a, b <= 6
    beta_checked = 0
    for a in range(7):
        for b in range(7):
            coeffs = [Fraction(0)] * (a + b + 1)
            for j in range(b + 1):
                coeffs[a + j] += Fraction((-1) ** j * math.comb(b, j))
            lhs = exact_poly_integral_01(coeffs)
            rhs = Fraction(math.factorial(a) * math.factorial(b), math.factorial(a + b + 1))
            assert lhs == rhs
            beta_checked += 1

    beta_3_3 = Fraction(math.factorial(3) * math.factorial(3), math.factorial(7))
    assert beta_3_3 == Fraction(1, 140)

    quotients = {}
    for k in (4, 5, 6, 7):
        assert 840 % k == 0
        quotients[str(k)] = 840 // k
    assert quotients == {"4": 210, "5": 168, "6": 140, "7": 120}

    num_triples = math.comb(31, 3)
    assert num_triples == 4495 and num_triples > 840

    return {
        "beta_integrals_verified_count": beta_checked,
        "beta_3_3_exact": str(beta_3_3),
        "divisibility_840_quotients": quotients,
        "num_triples_C31_3": num_triples,
        "ambient_dimension": 840,
        "rank_excess": num_triples - 840,
        "passed": True,
    }


def verify_part5_opposite_exhaustive(max_n: int = 10) -> dict:
    """Exhaustively verify gap <= 1 for opposite orderings on all nonempty S <= [n], n=1..10."""
    total_subsets = 0
    max_gap_seen = 0
    for n in range(1, max_n + 1):
        # Row True: rank(a) = a; Row False: rank(a) = n - 1 - a
        for mask in range(1, 1 << n):
            total_subsets += 1
            elems = [a for a in range(n) if (mask >> a) & 1]
            mn = elems[0]
            mx = elems[-1]
            wins = {a: (1 if a == mn else 0) + (1 if a == mx else 0) for a in elems}
            gap = max(wins.values()) - min(wins.values())
            if gap > max_gap_seen:
                max_gap_seen = gap
            assert gap <= 1, f"Gap {gap} > 1 for n={n}, S={elems}"
    return {
        "max_n_exhaustively_tested": max_n,
        "total_nonempty_subsets_checked": total_subsets,
        "max_gap_observed": max_gap_seen,
        "passed": max_gap_seen <= 1,
    }


def main():
    t0 = time.perf_counter()
    lean_path = sys.argv[1] if len(sys.argv) > 1 else "lean/mo-110769.lean"
    out_json = sys.argv[2] if len(sys.argv) > 2 else "reports/verification_report.json"

    hygiene = static_hygiene_audit(lean_path)
    p2a = verify_part2a_biased_bessel()
    p2b = verify_part2b_three_deletions()
    p3 = verify_part3_gram_beta()
    p4 = verify_part4_840_obstruction()
    p5 = verify_part5_opposite_exhaustive(10)
    elapsed = round(time.perf_counter() - t0, 4)

    report = {
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "problem": "mo-110769",
        "proof_file": os.path.relpath(lean_path),
        "proof_sha256": hygiene["sha256"],
        "static_hygiene": hygiene,
        "independent_verification": {
            "part2a_biased_bessel_32_1024": p2a,
            "part2b_three_deletion_counting": p2b,
            "part3_gram_beta_constants": p3,
            "part4_840_linear_dependence_beta": p4,
            "part5_opposite_exhaustive_n1_to_10": p5,
            "elapsed_seconds": elapsed,
            "all_passed": all(x["passed"] for x in (p2a, p2b, p3, p4, p5)) and hygiene["hygiene_passed"],
        },
    }

    os.makedirs(os.path.dirname(out_json) or ".", exist_ok=True)
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2)
    print(json.dumps(report, indent=2))
    assert report["independent_verification"]["all_passed"], "Independent verification failed!"


if __name__ == "__main__":
    main()
