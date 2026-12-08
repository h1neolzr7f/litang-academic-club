#!/usr/bin/env python3
"""Stage 1: Independent Dual Verification for mo-497814.

Stdlib-only Python 3 script sharing zero code with Lean 4 that independently verifies:
  1. Static Lean 4 hygiene audit (lines, bytes, SHA-256, declaration counts, zero forbidden tokens).
  2. Exhaustive mod-2 Adem expansion & tail-index theorem verification across all non-admissible
     pairs (n, I) with total degree n + sum(I) <= 16 (plus n = 0 and admissible edge cases),
     simultaneously verifying the GoodWord tail-excess invariant and strict weight descent at
     every single Adem rewrite step.
  3. Independent algebraic verification of the Bullett-Macdonald generating-function identity,
     mod-2 Adem relations on F_2[t_1,...,t_m], and Serre-Cartan unitriangular target-exponent
     evaluation for all admissible monomials of degree <= 8.
"""
import hashlib
import json
import os
import re
import sys
import time
from collections import defaultdict
from functools import lru_cache


# ---------------------------------------------------------------------------
# 1. Static Lean 4 Hygiene Audit
# ---------------------------------------------------------------------------

def strip_lean_comments(src: str) -> str:
    # Remove block comments /- ... -/ (non-nested/nested) and line comments -- ...
    out = []
    i, n = 0, len(src)
    depth = 0
    while i < n:
        if depth == 0 and src[i:i+2] == "--":
            while i < n and src[i] != "\n":
                i += 1
        elif src[i:i+2] == "/-":
            depth += 1
            i += 2
        elif depth > 0 and src[i:i+2] == "-/":
            depth -= 1
            i += 2
        elif depth == 0:
            out.append(src[i])
            i += 1
        else:
            i += 1
    return "".join(out)


def audit_lean_hygiene(lean_path: str) -> dict:
    raw = open(lean_path, "rb").read()
    src = raw.decode("utf-8")
    code = strip_lean_comments(src)
    lines = src.splitlines()

    thm_lemma_pat = re.compile(r"^\s*(?:private\s+|protected\s+)?(?:theorem|lemma)\s+([A-Za-z0-9_'.]+)", re.M)
    def_pat = re.compile(r"^\s*(?:noncomputable\s+|private\s+|protected\s+)?(?:def|abbrev)\s+([A-Za-z0-9_'.]+)", re.M)

    thm_lemmas = thm_lemma_pat.findall(code)
    defs = def_pat.findall(code)

    forbidden_tokens = [
        "sorry", "admit", "axiom", "native_decide", "unsafe",
        "implemented_by", "@[extern]", "Lean.ofReduceBool", "partial",
    ]
    forbidden_hits = {}
    for tok in forbidden_tokens:
        pat = re.compile(r"\b" + re.escape(tok) + r"\b") if tok[0].isalpha() else re.compile(re.escape(tok))
        hits = pat.findall(code)
        if hits:
            forbidden_hits[tok] = len(hits)

    return {
        "file": os.path.basename(lean_path),
        "lines": len(lines),
        "bytes": len(raw),
        "sha256": hashlib.sha256(raw).hexdigest(),
        "theorem_and_lemma_count": len(thm_lemmas),
        "definition_count": len(defs),
        "forbidden_token_hits": forbidden_hits,
        "clean": len(forbidden_hits) == 0,
    }


# ---------------------------------------------------------------------------
# 2. Independent Mod-2 Adem Rewriter & Tail-Excess Invariant Verifier
# ---------------------------------------------------------------------------

def binom_mod2(n: int, k: int) -> int:
    if k < 0 or k > n:
        return 0
    return 1 if (k & (n - k)) == 0 else 0


def is_admissible(seq: tuple) -> bool:
    if any(x <= 0 for x in seq):
        return False
    return all(seq[i] >= 2 * seq[i + 1] for i in range(len(seq) - 1))


def weight(seq: tuple) -> int:
    return sum((r + 1) * x for r, x in enumerate(seq))


def all_good(M: int, w: tuple) -> bool:
    n = len(w)
    for r in range(n):
        if M + sum(w[r + 1:]) > w[r]:
            return False
    return True


def almost_good(M: int, w: tuple) -> bool:
    n = len(w)
    bad = [r for r in range(n) if M + sum(w[r + 1:]) > w[r]]
    return len(bad) <= 1


def good_word(M: int, k: int, w: tuple) -> bool:
    if any(x <= 0 for x in w):
        return False
    if len(w) == k and all_good(M, w):
        return True
    if len(w) == k + 1 and almost_good(M, w):
        return True
    return False


@lru_cache(maxsize=None)
def adem_expand(seq: tuple) -> frozenset:
    """Return the exact admissible basis support of Sq^seq in A_2."""
    seq = tuple(x for x in seq if x > 0)
    for idx in range(len(seq) - 1):
        a, b = seq[idx], seq[idx + 1]
        if a < 2 * b:
            res = set()
            prefix = seq[:idx]
            suffix = seq[idx + 2:]
            for j in range(a // 2 + 1):
                if binom_mod2(b - j - 1, a - 2 * j):
                    nxt = prefix + (a + b - j,) + ((j,) if j > 0 else ()) + suffix
                    res.symmetric_difference_update(adem_expand(nxt))
            return frozenset(res)
    return frozenset([seq])


def trace_invariant_and_weight(M: int, k: int, start: tuple) -> tuple:
    """Verify GoodWord(M, k, w) and strict weight descent along the full reduction DAG."""
    steps = 0
    max_weight_drop = 0
    seen = set()
    stack = [start]
    while stack:
        w = stack.pop()
        if w in seen:
            continue
        seen.add(w)
        assert good_word(M, k, w), f"GoodWord invariant violated: M={M}, k={k}, w={w}"
        for idx in range(len(w) - 1):
            a, b = w[idx], w[idx + 1]
            if a < 2 * b:
                prefix, suffix = w[:idx], w[idx + 2:]
                w_wt = weight(w)
                for j in range(a // 2 + 1):
                    if binom_mod2(b - j - 1, a - 2 * j):
                        nxt = prefix + (a + b - j,) + ((j,) if j > 0 else ()) + suffix
                        nxt_wt = weight(nxt)
                        assert nxt_wt < w_wt, f"Weight did not decrease: {w} ({w_wt}) -> {nxt} ({nxt_wt})"
                        steps += 1
                        if w_wt - nxt_wt > max_weight_drop:
                            max_weight_drop = w_wt - nxt_wt
                        stack.append(nxt)
                break
    return steps, max_weight_drop


def gen_admissible_of_degree(deg: int, min_last: int = 1):
    """Generate all non-empty admissible tuples of exact total degree `deg`."""
    if deg < min_last:
        return
    # Length 1: (deg,)
    yield (deg,)
    # Length >= 2: choose head a, tail R with sum(R) = deg - a and a >= 2 * R[0]
    for a in range(2, deg):
        rem = deg - a
        for R in gen_admissible_of_degree(rem, min_last):
            if a >= 2 * R[0]:
                yield (a,) + R


def verify_exhaustive_adem(max_deg: int = 16) -> dict:
    t0 = time.perf_counter()
    total_non_adm_pairs = 0
    total_all_pairs = 0
    total_terms_in_expansions = 0
    len_k_terms_checked = 0
    len_k_tight_hits = 0      # j_k == i_k
    len_k_strict_hits = 0     # j_k > i_k
    len_k1_terms_checked = 0
    total_dag_steps = 0
    max_weight_drop = 0
    by_degree = {}
    worked_examples = []

    for deg in range(2, max_deg + 1):
        deg_non_adm = 0
        deg_len_k = 0
        deg_len_k1 = 0
        for n in range(0, deg):
            rem = deg - n
            for I in gen_admissible_of_degree(rem):
                total_all_pairs += 1
                k = len(I)
                M = I[-1]
                supp = adem_expand((n,) + I)
                total_terms_in_expansions += len(supp)

                is_non_adm = (n > 0 and n < 2 * I[0])
                if is_non_adm:
                    total_non_adm_pairs += 1
                    deg_non_adm += 1
                    steps, mdrop = trace_invariant_and_weight(M, k, (n,) + I)
                    total_dag_steps += steps
                    if mdrop > max_weight_drop:
                        max_weight_drop = mdrop

                for J in supp:
                    assert is_admissible(J), f"Non-admissible output {J}"
                    assert sum(J) == deg, f"Degree mismatch: {J} vs {deg}"
                    assert len(J) in (k, k + 1), f"Unexpected length {len(J)} for k={k}: ({n}, {I}) -> {J}"
                    if len(J) == k:
                        assert J[-1] >= M, f"MAIN THEOREM VIOLATION: ({n}, {I}) -> {J}"
                        len_k_terms_checked += 1
                        if is_non_adm:
                            deg_len_k += 1
                        if J[-1] == M:
                            len_k_tight_hits += 1
                        else:
                            len_k_strict_hits += 1
                    else:
                        len_k1_terms_checked += 1
                        if is_non_adm:
                            deg_len_k1 += 1

        by_degree[str(deg)] = {
            "non_admissible_pairs": deg_non_adm,
            "length_k_terms": deg_len_k,
            "length_k_plus_1_terms": deg_len_k1,
        }

    # Curate representative worked examples for the paper table
    showcase = [
        (3, (2, 1)),
        (5, (4, 2)),
        (4, (4, 2)),
        (4, (5, 2)),
        (4, (6, 3)),
        (4, (8, 2)),
        (5, (6, 3, 1)),
        (4, (10, 5, 2)),
    ]
    for n, I in showcase:
        supp = sorted(adem_expand((n,) + I), key=lambda x: (len(x), list(reversed(x))))
        k = len(I)
        M = I[-1]
        len_k = [list(J) for J in supp if len(J) == k]
        len_k1 = [list(J) for J in supp if len(J) == k + 1]
        worked_examples.append({
            "n": n,
            "I": list(I),
            "degree": n + sum(I),
            "k": k,
            "i_k": M,
            "length_k_terms": len_k,
            "length_k_plus_1_terms": len_k1,
            "min_last_index_len_k": min((J[-1] for J in len_k), default=None),
        })

    elapsed = time.perf_counter() - t0
    return {
        "max_degree": max_deg,
        "total_all_pairs_checked": total_all_pairs,
        "total_non_admissible_pairs_checked": total_non_adm_pairs,
        "total_expansion_terms": total_terms_in_expansions,
        "length_k_terms_verified": len_k_terms_checked,
        "length_k_tight_equal_ik": len_k_tight_hits,
        "length_k_strictly_gt_ik": len_k_strict_hits,
        "length_k_plus_1_terms": len_k1_terms_checked,
        "invariant_dag_steps_verified": total_dag_steps,
        "max_single_step_weight_drop": max_weight_drop,
        "counterexamples_found": 0,
        "by_degree": by_degree,
        "worked_examples": worked_examples,
        "elapsed_seconds": round(elapsed, 4),
    }


# ---------------------------------------------------------------------------
# 3. Bullett-Macdonald Identity & Serre-Cartan Unitriangularity in F_2[t_1..t_m]
# ---------------------------------------------------------------------------

def mv_add(p: dict, q: dict) -> dict:
    out = dict(p)
    for k, v in q.items():
        nv = (out.get(k, 0) + v) & 1
        if nv:
            out[k] = 1
        elif k in out:
            del out[k]
    return out


def sq_op_mv(n: int, poly: dict, m: int) -> dict:
    """Apply Sq^n to f in F_2[t_1, ..., t_m] via exact binomial formula."""
    res = {}
    for d in poly:
        # Need c_0 + ... + c_{m-1} = n with 0 <= c_i <= d_i and binom(d_i, c_i) == 1 mod 2
        # Generate valid c tuples recursively
        def rec(idx: int, rem: int, cur: list):
            if idx == m:
                if rem == 0:
                    e = tuple(d[i] + cur[i] for i in range(m))
                    if e in res:
                        del res[e]
                    else:
                        res[e] = 1
                return
            di = d[idx]
            hi = min(di, rem)
            for c in range(hi + 1):
                if binom_mod2(di, c):
                    cur.append(c)
                    rec(idx + 1, rem - c, cur)
                    cur.pop()
        rec(0, n, [])
    return res


def sq_word_mv(word: tuple, poly: dict, m: int) -> dict:
    cur = poly
    for a in reversed(word):
        cur = sq_op_mv(a, cur, m)
        if not cur:
            break
    return cur


def poly_x_mul_1_plus_x_pow(p_x: int, p_1px: int) -> list:
    """Return list of coefficients in F_2 of X^{p_x} * (1 + X)^{p_1px}."""
    deg = p_x + p_1px
    coeffs = [0] * (deg + 1)
    for r in range(p_1px + 1):
        if binom_mod2(p_1px, r):
            coeffs[p_x + r] ^= 1
    return coeffs


def verify_bullett_macdonald_and_serre_cartan() -> dict:
    t0 = time.perf_counter()

    # Part 3A: Bullett-Macdonald identity in F_2[t_1,...,t_m][X]
    bm_checks = 0
    test_polys = [
        (1, {(1,): 1}),
        (2, {(1, 1): 1}),
        (3, {(1, 1, 1): 1}),
        (3, {(2, 1, 0): 1, (0, 1, 2): 1}),
        (4, {(1, 1, 1, 1): 1}),
    ]
    for m, f in test_polys:
        for N in range(0, 9):
            lhs = defaultdict(dict)  # deg_X -> MvPoly
            rhs = defaultdict(dict)
            for j in range(N + 1):
                val_l = sq_op_mv(N - j, sq_op_mv(j, f, m), m)
                if val_l:
                    for deg_x, c in enumerate(poly_x_mul_1_plus_x_pow(2 * j, N - j)):
                        if c:
                            lhs[deg_x] = mv_add(lhs[deg_x], val_l)
                val_r = sq_op_mv(j, sq_op_mv(N - j, f, m), m)
                if val_r:
                    for deg_x, c in enumerate(poly_x_mul_1_plus_x_pow(j, 2 * (N - j))):
                        if c:
                            rhs[deg_x] = mv_add(rhs[deg_x], val_r)
            all_degs = set(lhs.keys()) | set(rhs.keys())
            for d in all_degs:
                assert lhs.get(d, {}) == rhs.get(d, {}), f"BM mismatch m={m}, N={N}, deg={d}"
            bm_checks += 1

    # Part 3B: Direct Adem relation check on F_2[t_1,t_2,t_3] for all a < 2b, a + b <= 10
    adem_rep_checks = 0
    f3 = {(1, 1, 1): 1, (2, 1, 1): 1}
    for total in range(2, 11):
        for a in range(1, total):
            b = total - a
            if a < 2 * b:
                lhs = sq_op_mv(a, sq_op_mv(b, f3, 3), 3)
                rhs = {}
                for j in range(a // 2 + 1):
                    if binom_mod2(b - j - 1, a - 2 * j):
                        rhs = mv_add(rhs, sq_op_mv(a + b - j, sq_op_mv(j, f3, 3), 3))
                assert lhs == rhs, f"Adem relation failed on PolyRing 3 for ({a}, {b})"
                adem_rep_checks += 1

    # Part 3C: Serre-Cartan unitriangularity via targetExp for all admissible J of degree <= 8
    def excess(J: tuple) -> int:
        if not J:
            return 0
        if len(J) == 1:
            return J[0]
        return (J[0] - 2 * J[1]) + excess(J[1:])

    def target_exp(m: int, J: tuple) -> tuple:
        if not J:
            return tuple([1] * m)
        sub = target_exp(m, J[1:])
        ex = excess(J)
        return tuple(2 * sub[i] if i < ex else 1 for i in range(m))

    sc_pairs_checked = 0
    sc_admissible_count = 0
    max_sc_deg = 8
    for deg in range(1, max_sc_deg + 1):
        adms = list(gen_admissible_of_degree(deg))
        sc_admissible_count += len(adms)
        # Sort by (len(J), list(reversed(J)))
        adms.sort(key=lambda J: (len(J), list(reversed(J))))
        m = deg  # excess(J) <= deg for all admissible J of degree deg
        base_mon = {tuple([1] * m): 1}
        evals = {J: sq_word_mv(J, base_mon, m) for J in adms}
        for idx_j, J in enumerate(adms):
            t_exp = target_exp(m, J)
            for idx_jp, Jp in enumerate(adms):
                if idx_jp <= idx_j:
                    coeff = evals[Jp].get(t_exp, 0)
                    expected = 1 if idx_jp == idx_j else 0
                    assert coeff == expected, f"Serre-Cartan fail deg={deg}, J={J}, J'={Jp}: got {coeff}"
                    sc_pairs_checked += 1

    elapsed = time.perf_counter() - t0
    return {
        "bullett_macdonald_identities_verified": bm_checks,
        "adem_representation_relations_verified": adem_rep_checks,
        "serre_cartan_max_degree": max_sc_deg,
        "serre_cartan_admissible_monomials": sc_admissible_count,
        "serre_cartan_triangular_entries_verified": sc_pairs_checked,
        "elapsed_seconds": round(elapsed, 4),
    }


def main():
    lean_path = sys.argv[1] if len(sys.argv) > 1 else "lean/mo-497814.lean"
    out_json = sys.argv[2] if len(sys.argv) > 2 else "reports/verification_report.json"

    hygiene = audit_lean_hygiene(lean_path)
    assert hygiene["clean"], f"Lean hygiene check failed: {hygiene['forbidden_token_hits']}"

    stmt_path = os.path.join(os.path.dirname(lean_path), "OMAStatements", "S_mo_497814.lean")
    stmt_sha = hashlib.sha256(open(stmt_path, "rb").read()).hexdigest() if os.path.isfile(stmt_path) else None

    adem_res = verify_exhaustive_adem(max_deg=16)
    bm_sc_res = verify_bullett_macdonald_and_serre_cartan()

    report = {
        "problem_id": "mo-497814",
        "proof_sha256": hygiene["sha256"],
        "statement_sha256": stmt_sha,
        "static_hygiene": hygiene,
        "exhaustive_adem_verification": adem_res,
        "bullett_macdonald_and_serre_cartan": bm_sc_res,
        "all_checks_passed": True,
    }
    os.makedirs(os.path.dirname(out_json) or ".", exist_ok=True)
    with open(out_json, "w", encoding="utf-8") as f:
        json.dump(report, f, indent=2, ensure_ascii=False)
    print(json.dumps(report, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
