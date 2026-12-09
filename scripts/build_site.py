#!/usr/bin/env python3
"""Build tiered SSR docs/index.html (with JSON-LD), agent-ready docs/llms.txt, sitemap.xml, robots.txt, and README.md."""
import html
import json
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA_PATH = os.path.join(ROOT, "data", "papers.json")
DOCS = os.path.join(ROOT, "docs")

CAT_ORDER = [
    ("mathematical_physics", "数学物理与量子多体", "Mathematical Physics & Quantum Many-Body"),
    ("metric_geometry", "度量几何与泛函分析", "Metric Geometry & Functional Analysis"),
    ("combinatorics", "组合、图论与离散几何", "Combinatorics, Graph Theory & Discrete Geometry"),
    ("number_theory", "数论与序列理论", "Number Theory & Sequences"),
    ("algebra", "代数、群论与代数几何", "Algebra, Group Theory & Algebraic Geometry"),
    ("topology", "拓扑与微分几何", "Topology & Differential Geometry"),
    ("analysis", "分析与对称空间几何", "Analysis & Symmetric Spaces"),
    ("probability", "概率论与随机图", "Probability & Random Graphs"),
    ("order_linal", "序理论、范畴论与数值线性代数", "Order Theory, Category Theory & Numerical Linear Algebra"),
]

TIER_ORDER = ["dual_kernel_flagship", "flagship", "formalization", "literal_note"]

DK_ORDER = ["lac-dk-06", "lac-dk-05", "lac-dk-04", "lac-dk-03", "lac-dk-02", "lac-dk-01"]

FLAGSHIP_ORDER = [
    "mo-514640",
    "mo-474314",
    "mo-497814",
    "mo-499500",
    "mo-156682",
    "mo-110769",
    "oeis-a205532",
    "oeis-a172470",
    "mo-375886",
    "oeis-a035319",
]

MEMBERS = [
    ("litangking", "0009-0004-8721-354X", "通讯作者"),
    ("yv bian", "0009-0002-6149-1264", "共同作者"),
    ("hanhai bei", "0009-0002-3372-995X", "共同作者"),
    ("freeman", "0009-0004-0913-7297", "共同作者"),
    ("12gg", "0009-0001-2046-7703", "共同作者"),
    ("YAN SANG", "0009-0001-8935-8572", "共同作者"),
    ("JKLORI", "0009-0003-8860-3972", "共同作者"),
    ("zorda", "0009-0003-7762-847X", "共同作者（第 14 篇起）"),
    ("Jasm1ne", "0009-0002-4589-3749", "共同作者（第 22 篇起）"),
]


def esc(s):
    return html.escape(str(s), quote=True)


MONOREPO_BASE = "https://github.com/h1neolzr7f/litang-academic-club"
PAGES_BASE = "https://h1neolzr7f.github.io/litang-academic-club"
CATALOG_AUDIT_WORKFLOW = f"{MONOREPO_BASE}/actions/workflows/verify-catalog.yml"
CATALOG_AUDIT_BADGE = f"{CATALOG_AUDIT_WORKFLOW}/badge.svg"
INDEXNOW_KEY = "e778f83e19c72329db3cf7eb14fb5fe7"
HF_SPACE_URL = "https://huggingface.co/spaces/master-is-six/verified-ai-systems-lab"

SYSTEMS_PREPRINTS = [
    {
        "slug": "spectr-gbv-erratum-zerosort",
        "id": "sys-01",
        "version": "1.0.3",
        "date": "2026-12-09",
        "highwire_date": "2026/12/09",
        "doi": "10.5281/zenodo.24999008",
        "zenodo_id": "24999008",
        "zenodo_url": "https://zenodo.org/records/24999008",
        "github_url": "https://github.com/h1neolzr7f/spectr-gbv-erratum-zerosort",
        "pdf_url": "https://github.com/h1neolzr7f/spectr-gbv-erratum-zerosort/releases/download/v1.0.3/main.pdf",
        "ci_badge": "https://github.com/h1neolzr7f/spectr-gbv-erratum-zerosort/actions/workflows/verify.yml/badge.svg",
        "ci_url": "https://github.com/h1neolzr7f/spectr-gbv-erratum-zerosort/actions/workflows/verify.yml",
        "page_url": f"{PAGES_BASE}/systems/spectr-gbv-erratum-zerosort/",
        "title": "A Machine-Checked Refutation of SpecTr-GBV (arXiv:2604.25925) and Zero-Sort Lossless Multi-Draft Speculative Verifiers",
        "short_zh": "SpecTr-GBV (arXiv:2604.25925v1) 机检反驳与 ZeroSort / ZeroSync 无损多草稿验证器",
        "badge_label": "Pure Lean 4.36.0 (14 Theorems) · CUDA ZeroSync · Erratum",
        "bibtex_key": "litangking2026spectrgbv",
        "keywords": [
            "SpecTr-GBV",
            "arXiv:2604.25925",
            "ZeroSort",
            "ZeroSync",
            "speculative decoding",
            "optimal transport",
            "Lean 4",
            "formal verification",
            "CUDA",
            "erratum",
            "LLM inference",
        ],
        "abstract": (
            "We present a machine-checked Lean 4.36.0 refutation of the distribution-preservation claim "
            "(Theorem 4.2 and Algorithm 1 both with and without H) of SpecTr-GBV (Lin et al., arXiv:2604.25925v1), "
            "together with a formally verified zero-sort family of lossless multi-draft speculative decoding verifiers. "
            "An executable finite-state probabilistic interpreter of SpecTr-GBV Algorithm 1 in pure Lean 4.36.0 core "
            "(14 public theorems, 494 lines, zero Mathlib, zero sorry, standard axioms only) proves exact emission "
            "755/810 = 151/162 != 9/10 (TV = 13/405 with H) and 1829/2025 != 9/10 (TV = 13/4050 without H), and proves "
            "that the Eq. (4) 0/0 singularity at p = q = [1/2, 1/2] is reached with positive probability 2/9 (with H) "
            "and 1/9 (without H). Across a 20x20 rational grid, 380/380 pairs are distorted (max TV = 11/100); on "
            "V = 1,000 Zipf (N = 100,000), distortion scales with K in {2, 4, 8} (TV = 0.1343 to 0.2195). As a drop-in "
            "replacement, 11 constructive rational-model Lean theorems certify Repaired Greedy-OT (with support-collapse "
            "repair) and Traversal-WOR telescoping. On equal-work [B, L=4, V=151,936] NVIDIA Tesla T4 CUDA benchmarks, "
            "ZeroSync Greedy-OT achieves 1.73x (B=1) and 1.84x (B=8) complete draft+verify speedup over batched Sort-GBV "
            "(3.50x over serial Lazy at B=8), with 0 explicit Python syncs and 1 disclosed internal ATen multinomial sync."
        ),
        "summary_zh": (
            "纯核心 Lean 4.36.0（14 条定理，零 Mathlib/sorry）可执行解释器反驳 SpecTr-GBV (arXiv:2604.25925v1) 定理 4.2："
            "证明 Eq. (4) 0/0 奇点在 p=q 时以 2/9 概率真实可达，并给出 11 条构造性定理认证的 ZeroSort / ZeroSync 替换方案"
            "（Tesla T4 同等工作量 CUDA 实测 draft+verify 提速 1.73x–1.84x）。"
        ),
        "metrics": [
            ("Formal Proof", "Pure Lean 4.36.0 core (14 public theorems, 494 lines, 0 Mathlib, 0 sorry)"),
            ("Exact Distortion (V=2, K=2, L=1)", "755/810 = 151/162 != 9/10 (TV = 13/405 with H); 1829/2025 (TV = 13/4050 without H)"),
            ("Reachable Eq. (4) 0/0 Singularity", "Positive probability 2/9 (with H) and 1/9 (without H) at p = q = [1/2, 1/2]"),
            ("Empirical Zipf Distortion (V=1,000)", "TV = 0.1343 to 0.2195 for K in {2,4,8}; Repaired Greedy-OT at Oracle AR floor (Chi2 <= 24.82)"),
            ("Equal-Work T4 CUDA ZeroSync", "1.73x (B=1) and 1.84x (B=8) complete draft+verify over batched Sort-GBV (3.50x vs serial Lazy at B=8)"),
            ("CUDA Sync Audit", "0 explicit Python .item()/.any() syncs; 1 internal ATen multinomial sync transparently disclosed"),
        ],
        "extra_links": [],
    },
    {
        "slug": "veriroute-sq8-dynamic-ann",
        "id": "sys-02",
        "version": "1.0.3",
        "date": "2026-12-09",
        "highwire_date": "2026/12/09",
        "doi": "10.5281/zenodo.24999009",
        "zenodo_id": "24999009",
        "zenodo_url": "https://zenodo.org/records/24999009",
        "github_url": "https://github.com/h1neolzr7f/veriroute-sq8-dynamic-ann",
        "engine_url": "https://github.com/h1neolzr7f/veric-systems",
        "pdf_url": "https://github.com/h1neolzr7f/veriroute-sq8-dynamic-ann/releases/download/v1.0.3/main.pdf",
        "ci_badge": "https://github.com/h1neolzr7f/veriroute-sq8-dynamic-ann/actions/workflows/verify.yml/badge.svg",
        "ci_url": "https://github.com/h1neolzr7f/veriroute-sq8-dynamic-ann/actions/workflows/verify.yml",
        "page_url": f"{PAGES_BASE}/systems/veriroute-sq8-dynamic-ann/",
        "title": "VeriRoute-SQ8: Machine-Checked Outlier-Resistant Dynamic Graph Vector Search with 4x Traversal Code Compression and Quiescent-Read Concurrency",
        "short_zh": "VeriRoute-SQ8 抗离群值动态图向量检索与 veric-systems (C99+AVX2)",
        "badge_label": "Pure Lean 4.36.0 (28 Theorems) · C99+AVX2 · Dynamic ANN",
        "bibtex_key": "litangking2026veriroute",
        "keywords": [
            "VeriRoute-SQ8",
            "veric-systems",
            "dynamic ANN",
            "approximate nearest neighbor search",
            "vector search",
            "FWHT",
            "Walsh-Hadamard transform",
            "scalar quantization",
            "AVX2",
            "SIMD",
            "C99",
            "Lean 4",
            "formal verification",
            "SIFT-1M",
        ],
        "abstract": (
            "We present VeriRoute-SQ8, a zero-dependency C99+AVX2 dynamic graph vector routing architecture "
            "(implemented in veric-systems v1.5.3) backed by 28 machine-checked theorems in pure Lean 4.36.0 core "
            "(817 lines, 38,987 bytes, zero Mathlib, zero sorry, standard axioms only). The proofs certify 64-bit "
            "versioned-edge ABA-safe deletion (and a 16-bit wrap counterexample at 65536), sorted RobustPrune and "
            "repaired RP-Tuning reachability, zero-sqrt CRouting pruning and lossless prefix early-exit, inductive "
            "Block-128 FWHT butterfly-stage and cyclic-shift rational L2^2 isometry, per-coordinate unclipped rational "
            "quantization L2^2 error bounds, and all-stage AVX2 int32 overflow freedom up to D = 32,768. Lock-free "
            "concurrency is explicitly scoped to quiescent read-only queries (8-thread GCC TSan 0 data races), and 4x "
            "compression denotes traversal working-set SQ8 codes (4,117 B/vec total on 768D with FP32 reranking; pure "
            "SQ8-only mode supported via rerank_k=-1). Across equal-API, equal-recall M=32 Pareto sweeps (20,000 x 768D): "
            "on real BAAI/bge-base-en-v1.5 embeddings (ag_news, 1.23x ratio), VeriRoute-SQ8 beats paired FP32 MERIT by "
            "1.82x at equal R@10 = 0.958, surpasses USearch I8 (0.9136 cap -> 0.9680), and survives 50% in-place deletion "
            "at R@10 = 0.9642 (0 rebuilds, 0 stale IDs, 0 slot growth); on a synthetic 12x-outlier 768D stress test, it "
            "achieves equal-recall Pareto dominance at R@10 = 0.9925 (3,655 QPS, P99 = 387 us) over FAISS HNSWFlat "
            "(R@10 = 0.9912, 2,050 QPS, P99 = 1,406 us; 1.78x QPS & 3.64x lower P99) and FAISS HNSWSQ (0.9712 cap), "
            "while Raw SQ8 (0.493) and USearch I8 (0.071) collapse. On SIFT-1M (1M x 128D), it achieves 1.70x-1.96x 1T "
            "speedup over paired FP32 with zero Recall@10 loss and 500,000 in-place deletions with 0 rebuilds."
        ),
        "summary_zh": (
            "零依赖单头文件 C99+AVX2 动态图向量检索（veric-systems v1.5.3），配 28 条纯核心 Lean 4.36.0 定理"
            "（FWHT 等距、AVX2 int32 无溢出至 D=32768、64-bit ABA 安全删除与静默只读无锁 8T TSan 0 竞争）；"
            "SIFT-1M 50% 原地删除零重建，768D BGE 达 1.82x 加速，12x 离群场景对 FAISS HNSWFlat 实现同召回 Pareto 占优。"
        ),
        "metrics": [
            ("Formal Proof", "Pure Lean 4.36.0 core (28 public theorems, 817 lines, 0 Mathlib, 0 sorry)"),
            ("Concurrency & Memory Scope", "Quiescent read-only lock-free (8T GCC TSan 0 races); 4x traversal SQ8 codes (4,117 B/vec total on 768D w/ FP32 rerank)"),
            ("Real BGE-768D (ag_news, 20k)", "1.82x vs paired FP32 at R@10=0.958 (3,350 vs 1,841 QPS); 50% deletes at R@10=0.9642 (0 rebuilds, 0 stale IDs)"),
            ("12x-Outlier 768D Pareto", "R@10=0.9925 (3,655 QPS, P99=387 us) vs FAISS HNSWFlat (R@10=0.9912, 2,050 QPS, P99=1,406 us: 1.78x QPS, 3.64x lower P99)"),
            ("Million-Scale SIFT-1M (1M x 128D)", "1.70x-1.96x 1T over paired FP32 (R@10 0.8625 vs 0.8619); 500k (50%) in-place deletes, 0 rebuilds, 0 slot growth"),
            ("C99+AVX2 Engine", "veric-systems v1.5.3 (single-header C99+AVX2/BMI2, ASan/UBSan/TSan CI, Python FFI)"),
        ],
        "extra_links": [
            ("veric-systems v1.5.3 (C99+AVX2 Engine)", "https://github.com/h1neolzr7f/veric-systems"),
        ],
    },
]


def build_system_paper_html(sp):
    authors_meta = "\n".join(
        f'  <meta name="citation_author" content="{esc(n)}" />'
        + (f'\n  <meta name="citation_author_orcid" content="{o}" />' if i == 0 else "")
        for i, (n, o, _) in enumerate(MEMBERS)
    )
    kw_str = ", ".join(sp["keywords"])
    jsonld_obj = {
        "@context": "https://schema.org",
        "@type": "ScholarlyArticle",
        "headline": sp["title"],
        "name": sp["title"],
        "abstract": sp["abstract"],
        "description": sp["abstract"],
        "datePublished": sp["date"],
        "version": sp["version"],
        "inLanguage": "en",
        "identifier": sp["doi"],
        "sameAs": [f"https://doi.org/{sp['doi']}", sp["zenodo_url"]],
        "url": sp["page_url"],
        "mainEntityOfPage": sp["page_url"],
        "encoding": {
            "@type": "MediaObject",
            "contentUrl": sp["pdf_url"],
            "encodingFormat": "application/pdf",
        },
        "codeRepository": sp["github_url"],
        "keywords": sp["keywords"],
        "license": "https://creativecommons.org/licenses/by/4.0/",
        "isAccessibleForFree": True,
        "publisher": {"@type": "Organization", "name": "Zenodo"},
        "author": [
            {
                "@type": "Person",
                "name": n,
                "identifier": f"https://orcid.org/{o}",
                "affiliation": {"@type": "Organization", "name": "Litang Academic Club"},
            }
            for n, o, _ in MEMBERS
        ],
    }
    bib_authors = " and ".join(n for n, _, _ in MEMBERS)
    bibtex = (
        f"@misc{{{sp['bibtex_key']},\n"
        f"  title        = {{{sp['title']}}},\n"
        f"  author       = {{{bib_authors}}},\n"
        f"  year         = {{2026}},\n"
        f"  month        = {{dec}},\n"
        f"  version      = {{v{sp['version']}}},\n"
        f"  publisher    = {{Zenodo}},\n"
        f"  doi          = {{{sp['doi']}}},\n"
        f"  url          = {{https://doi.org/{sp['doi']}}}\n"
        f"}}"
    )
    metrics_rows = "\n".join(
        f"      <tr><th>{esc(k)}</th><td>{esc(v)}</td></tr>"
        for k, v in sp["metrics"]
    )
    extra_btns = "".join(
        f'      <a class="btn" href="{esc(u)}" target="_blank" rel="noopener">{esc(lbl)}</a>\n'
        for lbl, u in sp.get("extra_links", [])
    )
    kw_badges = "".join(f'<span class="kw">{esc(k)}</span>' for k in sp["keywords"])
    return f"""<!DOCTYPE html>
<html lang="en">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>{esc(sp['title'])} — Litang Academic Club</title>
  <meta name="description" content="{esc(sp['abstract'][:300])}" />
  <link rel="canonical" href="{esc(sp['page_url'])}" />
  <meta name="citation_title" content="{esc(sp['title'])}" />
{authors_meta}
  <meta name="citation_publication_date" content="{esc(sp['highwire_date'])}" />
  <meta name="citation_online_date" content="{esc(sp['highwire_date'])}" />
  <meta name="citation_doi" content="{esc(sp['doi'])}" />
  <meta name="citation_pdf_url" content="{esc(sp['pdf_url'])}" />
  <meta name="citation_abstract_html_url" content="{esc(sp['page_url'])}" />
  <meta name="citation_keywords" content="{esc(kw_str)}" />
  <meta name="citation_language" content="en" />
  <meta name="citation_technical_report_institution" content="Litang Academic Club" />
  <meta name="citation_technical_report_number" content="v{esc(sp['version'])}" />
  <meta property="og:type" content="article" />
  <meta property="og:title" content="{esc(sp['title'])}" />
  <meta property="og:description" content="{esc(sp['abstract'][:260])}" />
  <meta property="og:url" content="{esc(sp['page_url'])}" />
  <script type="application/ld+json">{json.dumps(jsonld_obj, ensure_ascii=False)}</script>
  <style>
    :root {{ --bg: #f8f9fa; --surface: #ffffff; --ink: #1a202c; --muted: #4a5568; --border: #e2e8f0; --accent: #1d4ed8; --accent-soft: #eff6ff; }}
    * {{ box-sizing: border-box; }}
    body {{ margin: 0; font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", Roboto, sans-serif; background: var(--bg); color: var(--ink); line-height: 1.65; }}
    .wrap {{ max-width: 920px; margin: 0 auto; padding: 28px 20px 60px; }}
    .crumb {{ font-size: 13.5px; color: var(--muted); margin-bottom: 14px; }}
    .crumb a {{ color: var(--accent); text-decoration: none; }}
    .card {{ background: var(--surface); border: 1px solid var(--border); border-radius: 6px; padding: 24px 26px; margin-bottom: 18px; }}
    .pill {{ display: inline-block; background: var(--accent-soft); color: var(--accent); border: 1px solid #bfdbfe; border-radius: 999px; padding: 2px 10px; font-size: 12.5px; font-weight: 600; margin-bottom: 10px; }}
    h1 {{ font-size: 1.6rem; line-height: 1.3; margin: 0 0 10px; }}
    .authors {{ font-size: 14px; color: var(--muted); margin: 0 0 12px; }}
    .authors a {{ color: var(--accent); text-decoration: none; }}
    .meta {{ font-size: 13.5px; color: var(--muted); display: flex; flex-wrap: wrap; gap: 10px 18px; margin-bottom: 16px; }}
    .actions {{ display: flex; flex-wrap: wrap; gap: 10px; margin-top: 14px; }}
    .btn {{ display: inline-block; padding: 8px 14px; border-radius: 4px; border: 1px solid var(--border); background: var(--surface); color: var(--ink); text-decoration: none; font-size: 13.5px; font-weight: 500; }}
    .btn:hover {{ border-color: var(--accent); color: var(--accent); }}
    .btn-primary {{ background: var(--accent); border-color: var(--accent); color: #fff; }}
    .btn-primary:hover {{ color: #fff; opacity: 0.92; }}
    h2 {{ font-size: 1.12rem; margin: 0 0 10px; }}
    .notice {{ background: #fffbeb; border: 1px solid #fde68a; border-radius: 5px; padding: 12px 15px; font-size: 13.5px; color: #78350f; margin-bottom: 18px; }}
    table {{ width: 100%; border-collapse: collapse; font-size: 14px; }}
    th, td {{ text-align: left; padding: 9px 10px; border-bottom: 1px solid var(--border); vertical-align: top; }}
    th {{ width: 28%; color: var(--muted); font-weight: 600; }}
    .kws {{ display: flex; flex-wrap: wrap; gap: 6px; margin-top: 10px; }}
    .kw {{ font-size: 12px; background: var(--bg); border: 1px solid var(--border); border-radius: 3px; padding: 2px 8px; color: var(--muted); }}
    pre {{ background: var(--bg); border: 1px solid var(--border); border-radius: 4px; padding: 14px; overflow-x: auto; font-size: 12.5px; line-height: 1.5; margin: 0; }}
    footer {{ font-size: 13px; color: var(--muted); display: flex; justify-content: space-between; flex-wrap: wrap; gap: 8px; margin-top: 22px; }}
    footer a {{ color: var(--accent); text-decoration: none; }}
  </style>
</head>
<body>
  <div class="wrap">
    <nav class="crumb"><a href="../../">Litang Academic Club (理塘学术俱乐部)</a> / Verified AI Systems &amp; Errata Preprints / <code>{esc(sp['slug'])}</code></nav>

    <article class="card">
      <div class="pill">{esc(sp['badge_label'])}</div>
      <h1>{esc(sp['title'])}</h1>
      <p class="authors">
        <strong>litangking</strong> (<a href="https://orcid.org/0009-0004-8721-354X" target="_blank" rel="noopener">ORCID: 0009-0004-8721-354X</a>), yv bian, hanhai bei, freeman, 12gg, YAN SANG, JKLORI, zorda, Jasm1ne · Litang Academic Club
      </p>
      <div class="meta">
        <span>Version: <strong>v{esc(sp['version'])}</strong></span>
        <span>Date: <strong>{esc(sp['date'])}</strong></span>
        <span>DOI: <a href="https://doi.org/{esc(sp['doi'])}" target="_blank" rel="noopener">{esc(sp['doi'])}</a></span>
        <span>License: CC-BY-4.0 (Preprint) / MIT (Code)</span>
      </div>
      <div class="actions">
        <a class="btn btn-primary" href="{esc(sp['pdf_url'])}" target="_blank" rel="noopener">Download Preprint PDF (v{esc(sp['version'])})</a>
        <a class="btn" href="{esc(sp['github_url'])}" target="_blank" rel="noopener">GitHub Repository</a>
        <a class="btn" href="{esc(sp['zenodo_url'])}" target="_blank" rel="noopener">Zenodo Record ({esc(sp['doi'])})</a>
{extra_btns}        <a class="btn" href="{HF_SPACE_URL}" target="_blank" rel="noopener">Live Interactive Lab (HF Space)</a>
      </div>
    </article>

    <div class="notice">
      <strong>Scope &amp; Review Boundary:</strong> Neither a Zenodo DOI, green public CI, nor machine-checked pure-core Lean 4.36.0 lemmas constitute independent peer review. All claim-to-evidence anchors and reproducibility scripts live in the linked GitHub repository.
    </div>

    <section class="card">
      <h2>Abstract</h2>
      <p>{esc(sp['abstract'])}</p>
      <div class="kws">{kw_badges}</div>
    </section>

    <section class="card">
      <h2>Verified Key Metrics (v{esc(sp['version'])})</h2>
      <table>
{metrics_rows}
      </table>
    </section>

    <section class="card">
      <h2>BibTeX Citation</h2>
      <pre>{esc(bibtex)}</pre>
    </section>

    <footer>
      <span>Litang Academic Club · <a href="../../">Back to Main Index</a> · <a href="../../llms.txt">llms.txt</a> · <a href="../../sitemap.xml">sitemap.xml</a></span>
      <span>Maintainer ORCID: <a href="https://orcid.org/0009-0004-8721-354X" target="_blank" rel="noopener">0009-0004-8721-354X</a></span>
    </footer>
  </div>
</body>
</html>
"""


def paper_blob_url(p, relpath):
    return f"{MONOREPO_BASE}/blob/main/papers/{p['slug']}/{relpath}"


def tier_rank(p):
    t = p.get("tier", "literal_note")
    tr = TIER_ORDER.index(t) if t in TIER_ORDER else 9
    if t == "dual_kernel_flagship":
        dr = DK_ORDER.index(p["id"]) if p["id"] in DK_ORDER else 99
        return (tr, dr, -p["lean_lines"])
    if t == "flagship":
        fr = FLAGSHIP_ORDER.index(p["id"]) if p["id"] in FLAGSHIP_ORDER else 99
        return (tr, fr, -p["lean_lines"])
    return (tr, 0, -p["lean_lines"])


def build():
    data = json.load(open(DATA_PATH, encoding="utf-8"))
    papers = data["papers"]
    papers_sorted = sorted(papers, key=tier_rank)

    dk_flagships = [p for p in papers_sorted if p.get("tier") == "dual_kernel_flagship"]
    flagships = [p for p in papers_sorted if p.get("tier") == "flagship"]
    formalizations = [p for p in papers_sorted if p.get("tier") == "formalization"]
    literal_notes = [p for p in papers_sorted if p.get("tier") == "literal_note"]

    dk_lines = sum(p["lean_lines"] for p in dk_flagships)
    dk_theorems = sum(p.get("headline_theorem_count", 0) for p in dk_flagships)
    oma_lines = sum(p["lean_lines"] for p in papers_sorted if p.get("tier") != "dual_kernel_flagship")
    oma_count = len(papers_sorted) - len(dk_flagships)

    # 1. Sync docs/papers.json
    with open(os.path.join(DOCS, "papers.json"), "w", encoding="utf-8") as fp:
        json.dump(data, fp, ensure_ascii=False, indent=2)

    # 2. Build Schema.org JSON-LD (ordered by curated tier)
    jsonld = {
        "@context": "https://schema.org",
        "@graph": [
            {
                "@type": "Organization",
                "@id": "https://h1neolzr7f.github.io/litang-academic-club/#org",
                "name": "Litang Academic Club",
                "alternateName": "理塘学术俱乐部",
                "url": "https://h1neolzr7f.github.io/litang-academic-club/",
                "sameAs": [
                    "https://zenodo.org/communities/litang-academic-club/",
                    "https://github.com/h1neolzr7f/litang-academic-club",
                    "https://github.com/h1neolzr7f/lean-harness-audit",
                    "https://orcid.org/0009-0004-8721-354X",
                ],
                "description": (
                    "Informal hobbyist group archiving empirical Lean 4 + Mathlib outputs from an automated AI formal-verification harness "
                    "(open audit gate at h1neolzr7f/lean-harness-audit): "
                    f"{len(dk_flagships)} dual-kernel archived repos (Lean 4.34.1 + Rust nanoda_bin) "
                    f"+ {oma_count} archived OMA entries against third-party frozen MathOverflow/OEIS statements."
                ),
            },
            {
                "@type": "ItemList",
                "name": "Litang Academic Club Lean 4 Preprint Catalog (Curated Tiers)",
                "numberOfItems": len(papers_sorted),
                "itemListElement": [
                    {
                        "@type": "ListItem",
                        "position": idx,
                        "item": {
                            "@type": "ScholarlyArticle",
                            "name": p["title"],
                            "description": p.get("scope_audit") or p["summary_zh"],
                            "identifier": p["doi"],
                            "sameAs": f"https://doi.org/{p['doi']}",
                            "url": p["zenodo_url"],
                            "codeRepository": p["github_url"],
                            "datePublished": p["date"],
                            "license": "https://creativecommons.org/licenses/by/4.0/",
                            "isAccessibleForFree": True,
                            "keywords": [
                                "Lean 4",
                                "Mathlib",
                                p.get("tier_label_en", ""),
                                p.get("novelty_category", ""),
                                p["kind"],
                            ],
                            "publisher": {"@type": "Organization", "name": "Zenodo"},
                            "author": [{"@type": "Person", "name": a} for a in p["authors"]],
                        },
                    }
                    for idx, p in enumerate(papers_sorted, 1)
                ],
            },
            {
                "@type": "ItemList",
                "name": "Verified AI Systems & Errata Preprints (Pure Lean 4.36.0 Core + Systems Benchmarks)",
                "numberOfItems": len(SYSTEMS_PREPRINTS),
                "itemListElement": [
                    {
                        "@type": "ListItem",
                        "position": idx,
                        "item": {
                            "@type": "ScholarlyArticle",
                            "name": sp["title"],
                            "description": sp["abstract"],
                            "identifier": sp["doi"],
                            "sameAs": [f"https://doi.org/{sp['doi']}", sp["zenodo_url"]],
                            "url": sp["page_url"],
                            "codeRepository": sp["github_url"],
                            "datePublished": sp["date"],
                            "license": "https://creativecommons.org/licenses/by/4.0/",
                            "isAccessibleForFree": True,
                            "keywords": sp["keywords"],
                            "publisher": {"@type": "Organization", "name": "Zenodo"},
                            "author": [
                                {"@type": "Person", "name": n, "identifier": f"https://orcid.org/{o}"}
                                for n, o, _ in MEMBERS
                            ],
                        },
                    }
                    for idx, sp in enumerate(SYSTEMS_PREPRINTS, 1)
                ],
            },
        ],
    }

    # 2B. Build Verified AI Systems & Errata Preprint Cards + Standalone Scholar Pages
    systems_cards = []
    for sp in SYSTEMS_PREPRINTS:
        sys_dir = os.path.join(DOCS, "systems", sp["slug"])
        os.makedirs(sys_dir, exist_ok=True)
        with open(os.path.join(sys_dir, "index.html"), "w", encoding="utf-8") as fp:
            fp.write(build_system_paper_html(sp))
        extra_html = "".join(
            f' · <a href="{esc(u)}" target="_blank" rel="noopener">{esc(lbl)}</a>'
            for lbl, u in sp.get("extra_links", [])
        )
        systems_cards.append(
            f'<article class="paper dk-card" data-id="{esc(sp["id"])}">\n'
            f'  <div class="paper-top">\n'
            f'    <span class="pid">{esc(sp["id"])}</span>\n'
            f'    <span class="tag tag-dk">{esc(sp["badge_label"])}</span>\n'
            f'    <span class="paper-stats">v{esc(sp["version"])} · {esc(sp["date"])}</span>\n'
            f'  </div>\n'
            f'  <h3 class="paper-title"><a href="systems/{esc(sp["slug"])}/">{esc(sp["title"])}</a></h3>\n'
            f'  <p class="paper-summary">{esc(sp["summary_zh"])}</p>\n'
            f'  <div class="paper-links">\n'
            f'    <a href="systems/{esc(sp["slug"])}/"><strong>Scholar 摘要页 &amp; BibTeX</strong></a> · '
            f'<a href="{esc(sp["pdf_url"])}" target="_blank" rel="noopener">PDF (v{esc(sp["version"])})</a> · '
            f'<a href="https://doi.org/{esc(sp["doi"])}" target="_blank" rel="noopener">DOI: {esc(sp["doi"])}</a> · '
            f'<a href="{esc(sp["github_url"])}" target="_blank" rel="noopener">GitHub</a>'
            f'{extra_html} · '
            f'<a href="{HF_SPACE_URL}" target="_blank" rel="noopener">Live HF Space</a>\n'
            f'  </div>\n'
            f'</article>\n'
        )

    # 3A. Render Tier 0 Dual-Kernel Flagship Cards
    dk_cards = []
    for p in dk_flagships:
        is_dis = p["kind"] == "disproof"
        pa_url = paper_blob_url(p, p["palomar_audit_file"])
        ch_url = paper_blob_url(p, "Challenge.lean")
        dk_cards.append(
            f'<article class="paper dk-card" data-id="{esc(p["id"])}">\n'
            f'  <div class="paper-top">\n'
            f'    <span class="pid">{esc(p["id"])}</span>\n'
            f'    <span class="tag tag-dk">双内核认证 · Lean 4.34.1 + Rust nanoda</span>\n'
            f'    <span class="tag {"tag-disproof" if is_dis else "tag-proof"}">{"反例" if is_dis else "证明"}</span>\n'
            f'    <span class="tag tag-cat">{esc(p["category_zh"])}</span>\n'
            f'    <span class="paper-stats">{p["lean_lines"]:,}L Lean 4.34.1 · {p.get("headline_theorem_count", 0)} 定理 · {p["pages"]}p · {p.get("palomar_duration_sec", 0)}s</span>\n'
            f'  </div>\n'
            f'  <h3 class="paper-title">{esc(p["title"])}</h3>\n'
            f'  <p class="paper-zh">{esc(p["summary_zh"])}</p>\n'
            f'  <div class="audit-meta">\n'
            f'    <div><strong>纯 Mathlib TCB：</strong><code>Challenge.lean</code>（零自定义定义 · sha256:<code>{esc(p["challenge_sha256"][:12])}</code>） · <strong>状态：</strong>{esc(p["source_status"])}</div>\n'
            f'    <div><strong>双内核审计（Scope Audit）：</strong>{esc(p["scope_audit"])}</div>\n'
            f'  </div>\n'
            f'  <details class="stmt-details">\n'
            f'    <summary>展开纯 Mathlib 主定理入口与证明方法概要</summary>\n'
            f'    <p class="tech-note"><strong>Proof Technique:</strong> {esc(p["proof_technique_en"])}</p>\n'
            f'    <pre class="lean-code">{esc(p["statement_lean"])}</pre>\n'
            f'  </details>\n'
            f'  <div class="paper-links">\n'
            f'    <a href="{esc(p["zenodo_url"])}" target="_blank" rel="noopener">Zenodo {esc(p["doi"])}</a>\n'
            f'    <a href="{esc(p["pdf_url"])}" target="_blank" rel="noopener">PDF ({p["pages"]}p)</a>\n'
            f'    <a href="{esc(p["github_url"])}" target="_blank" rel="noopener">GitHub 源码</a>\n'
            f'    <a href="{esc(ch_url)}" target="_blank" rel="noopener">Challenge.lean</a>\n'
            f'    <a href="{esc(pa_url)}" target="_blank" rel="noopener">双内核审计 JSON</a>\n'
            f'    <button class="bib-btn" type="button" data-id="{esc(p["id"])}">BibTeX</button>\n'
            f'  </div>\n'
            f'</article>'
        )

    # 3B. Render Tier 1 Highlight Cards
    flagship_cards = []
    for p in flagships:
        is_dis = p["kind"] == "disproof"
        nov_lbl = "原创开放题" if p.get("novelty_category") == "original_open_problem" else "大型形式化工程"
        nov_cls = "tag-ssr" if p.get("novelty_category") == "original_open_problem" else "tag-sr"
        ci_badge = (
            f'<a href="{esc(CATALOG_AUDIT_WORKFLOW)}" target="_blank" rel="noopener" class="ci-badge-link">'
            f'<img src="{esc(CATALOG_AUDIT_BADGE)}" alt="Catalog audit" height="18" loading="lazy" /></a>'
            if p.get("lean_ci_badge")
            else ""
        )
        pr_html = (
            f'<a href="{esc(p["upstream_pr"])}" target="_blank" rel="noopener">OMA PR #{p["upstream_pr_number"]}</a>'
            if p.get("upstream_pr")
            else ""
        )
        dev_html = (
            f'<a href="{esc(p["deviations_url"])}" target="_blank" rel="noopener">DEVIATIONS.md</a>'
            if p.get("deviations_url")
            else ""
        )
        flagship_cards.append(
            f'<article class="paper flagship-card" data-id="{esc(p["id"])}">\n'
            f'  <div class="paper-top">\n'
            f'    <span class="pid">{esc(p["id"])}</span>\n'
            f'    <span class="tag {nov_cls}">{nov_lbl}</span>\n'
            f'    <span class="tag {"tag-disproof" if is_dis else "tag-proof"}">{"反例" if is_dis else "证明"}</span>\n'
            f'    <span class="tag tag-cat">{esc(p["category_zh"])}</span>\n'
            f'    {ci_badge}\n'
            f'    <span class="paper-stats">{p["lean_lines"]:,}L Lean 4.33.1 · {p["pages"]}p</span>\n'
            f'  </div>\n'
            f'  <h3 class="paper-title">{esc(p["title"])}</h3>\n'
            f'  <p class="paper-zh">{esc(p["summary_zh"])}</p>\n'
            f'  <div class="audit-meta">\n'
            f'    <div><strong>第三方冻结声明：</strong><code>{esc(p["statement_file"])}</code>（作者：{esc(p["statement_author"])}） · <strong>原题状态：</strong>{esc(p["source_status"])}</div>\n'
            f'    <div><strong>范围与偏差审计（Scope Audit）：</strong>{esc(p["scope_audit"])}</div>\n'
            f'  </div>\n'
            f'  <details class="stmt-details">\n'
            f'    <summary>展开 Lean 4 冻结主定理签名与证明技术概要（30 秒核对无 Translation Gap）</summary>\n'
            f'    <p class="tech-note"><strong>Proof Technique:</strong> {esc(p["proof_technique_en"])}</p>\n'
            f'    <pre class="lean-code">{esc(p["statement_lean"])}</pre>\n'
            f'  </details>\n'
            f'  <div class="paper-links">\n'
            f'    <a href="{esc(p["zenodo_url"])}" target="_blank" rel="noopener">Zenodo {esc(p["doi"])}</a>\n'
            f'    <a href="{esc(p["pdf_url"])}" target="_blank" rel="noopener">PDF</a>\n'
            f'    <a href="{esc(p["github_url"])}" target="_blank" rel="noopener">GitHub 源码</a>\n'
            f'    {dev_html}\n'
            f'    <a href="{esc(p["lean_ci_workflow"])}" target="_blank" rel="noopener">Archived Lean workflow</a>\n'
            f'    {pr_html}\n'
            f'    <a href="{esc(p["source_url"])}" target="_blank" rel="noopener">原问题</a>\n'
            f'    <button class="bib-btn" type="button" data-id="{esc(p["id"])}">BibTeX</button>\n'
            f'  </div>\n'
            f'</article>'
        )

    # 4. Pre-render ALL 42 cards into filterable archive (visible with JS OFF)
    cards_html = []
    for p in papers_sorted:
        is_dis = p["kind"] == "disproof"
        tier = p.get("tier", "literal_note")
        tier_cls = {
            "dual_kernel_flagship": "tag-dk",
            "flagship": "tag-ssr",
            "formalization": "tag-tier2",
            "literal_note": "tag-tier3",
        }[tier]
        pr_html = (
            f'<a href="{esc(p["upstream_pr"])}" target="_blank" rel="noopener">OMA PR #{p["upstream_pr_number"]}</a>'
            if p.get("upstream_pr")
            else ""
        )
        if p.get("verification_mode") == "dual_kernel_palomar":
            pa_url = paper_blob_url(p, p["palomar_audit_file"])
            ci_link = f'<a href="{esc(pa_url)}" target="_blank" rel="noopener">双内核审计</a>'
            dev_link = f'<a href="{esc(paper_blob_url(p, "Challenge.lean"))}" target="_blank" rel="noopener">Challenge.lean</a>'
            sha_short = (p.get("challenge_sha256") or "")[:12]
        else:
            ci_link = (
                f'<a href="{esc(p["lean_ci_workflow"])}" target="_blank" rel="noopener">Archived Lean workflow</a>'
                if p.get("lean_ci_workflow")
                else ""
            )
            dev_link = (
                f'<a href="{esc(p["deviations_url"])}" target="_blank" rel="noopener">DEVIATIONS.md</a>'
                if p.get("deviations_url")
                else ""
            )
            sha_short = (p.get("lean_sha256") or "")[:12]
        sha_badge = f' · sha256:{sha_short}' if sha_short else ""
        has_caveat = "SCOPE CAVEAT:" in (p.get("scope_audit") or "")
        scope_cls = "scope-line scope-caveat" if has_caveat else "scope-line"
        search_hay = esc(
            f"{p['id']} {p['title']} {p['summary_zh']} {p['doi']} {p['slug']} {p['category_zh']} "
            f"{p.get('tier_label_zh','')} {p.get('statement_author','')} {p.get('scope_audit','')}".lower()
        )
        src_link = (
            f'<a href="{esc(p["source_url"])}" target="_blank" rel="noopener">原问题</a>'
            if p.get("verification_mode") != "dual_kernel_palomar"
            else ""
        )
        cards_html.append(
            f'<article class="paper" data-id="{esc(p["id"])}" data-tier="{esc(tier)}" '
            f'data-cat="{esc(p["category"])}" data-kind="{esc(p["kind"])}" data-hay="{search_hay}">\n'
            f'  <div class="paper-top">\n'
            f'    <span class="pid">{esc(p["id"])}</span>\n'
            f'    <span class="tag {tier_cls}">{esc(p["tier_label_zh"])}</span>\n'
            f'    <span class="tag {"tag-disproof" if is_dis else "tag-proof"}">{"反例" if is_dis else "证明"}</span>\n'
            f'    <span class="tag tag-cat">{esc(p["category_zh"])}</span>\n'
            f'    <span class="paper-stats">{p["pages"]}p · {p["lean_lines"]:,}L{sha_badge}</span>\n'
            f'  </div>\n'
            f'  <h3 class="paper-title">{esc(p["title"])}</h3>\n'
            f'  <p class="paper-zh">{esc(p["summary_zh"])}</p>\n'
            f'  <p class="{scope_cls}"><strong>Statement:</strong> {esc(p["statement_author"])} · <strong>Audit:</strong> {esc(p["scope_audit"])}</p>\n'
            f'  <div class="paper-links">\n'
            f'    <a href="{esc(p["zenodo_url"])}" target="_blank" rel="noopener">Zenodo {esc(p["doi"])}</a>\n'
            f'    <a href="{esc(p["pdf_url"])}" target="_blank" rel="noopener">PDF</a>\n'
            f'    <a href="{esc(p["github_url"])}" target="_blank" rel="noopener">GitHub 源码</a>\n'
            f'    {ci_link}\n'
            f'    {dev_link}\n'
            f'    {pr_html}\n'
            f'    {src_link}\n'
            f'    <button class="bib-btn" type="button" data-id="{esc(p["id"])}">BibTeX</button>\n'
            f'  </div>\n'
            f'</article>'
        )

    cat_buttons = [f'<button class="cat-btn active" data-cat="all" type="button">全部学科 ({len(papers)})</button>']
    for k, zh, _ in CAT_ORDER:
        cnt = sum(1 for p in papers if p["category"] == k)
        if cnt:
            cat_buttons.append(f'<button class="cat-btn" data-cat="{k}" type="button">{esc(zh)} ({cnt})</button>')

    index_html = f"""<!DOCTYPE html>
<html lang="zh-CN">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>理塘学术俱乐部 · Litang Academic Club — {data['total_papers']} 篇 Lean 4 双内核与公网 CI 形式化数学档案</title>
  <meta name="description" content="理塘学术俱乐部（Litang Academic Club）在 Lean 4 + Mathlib 下完成的 {len(dk_flagships)} 篇双内核与公网 CI 验证归档（Lean 4.34.1 + Rust nanoda_bin）与 37 篇公网内核 CI 基准证明（总计 {data['total_papers']} 篇 Zenodo DOI，{data['total_lean_lines']:,} 行零 sorry Lean 4）。" />
  <link rel="canonical" href="https://h1neolzr7f.github.io/litang-academic-club/" />
  <script type="application/ld+json">{json.dumps(jsonld, ensure_ascii=False)}</script>
  <style>
    :root {{
      --bg: #fafaf8;
      --surface: #ffffff;
      --ink: #1c1917;
      --muted: #57534e;
      --faint: #78716c;
      --border: #e7e5e4;
      --accent: #285943;
      --accent-soft: #eef5f1;
      --disproof: #7c3a2d;
      --disproof-soft: #faf1ee;
      --dk: #b45309;
      --dk-soft: #fef3c7;
      --ssr: #1d4ed8;
      --ssr-soft: #eff6ff;
      --sr: #6d28d9;
      --sr-soft: #f5f3ff;
      --caveat: #92400e;
      --caveat-bg: #fffbeb;
    }}
    * {{ box-sizing: border-box; }}
    body {{
      margin: 0;
      background: var(--bg);
      color: var(--ink);
      font-family: -apple-system, BlinkMacSystemFont, "Segoe UI", "PingFang SC", "Noto Sans CJK SC", "Microsoft YaHei", sans-serif;
      font-size: 15px;
      line-height: 1.7;
      -webkit-font-smoothing: antialiased;
    }}
    .wrap {{ max-width: 980px; margin: 0 auto; padding: 44px 24px 72px; }}
    header {{ border-bottom: 1px solid var(--border); padding-bottom: 22px; margin-bottom: 22px; }}
    h1 {{ font-family: Georgia, "Noto Serif SC", "Songti SC", "STSong", serif; font-size: 28px; font-weight: 600; margin: 0 0 6px; }}
    h2 {{ font-family: Georgia, "Noto Serif SC", serif; font-size: 20px; font-weight: 600; margin: 30px 0 8px; }}
    .subtitle {{ color: var(--muted); font-size: 14px; margin: 0 0 12px; }}
    .intro {{ margin: 0 0 10px; color: #292524; max-width: 84ch; }}
    .intro-en {{ margin: 0 0 14px; color: var(--faint); font-size: 13.5px; max-width: 86ch; }}
    .meta-bar {{ display: flex; flex-wrap: wrap; gap: 10px 18px; font-size: 13.5px; color: var(--muted); }}
    .meta-bar a {{ color: var(--accent); text-decoration: none; border-bottom: 1px solid rgba(40, 89, 67, 0.25); }}
    .meta-bar a:hover {{ border-bottom-color: var(--accent); }}
    .note-box {{
      background: var(--surface); border: 1px solid var(--border); border-left: 3px solid var(--accent);
      padding: 14px 18px; margin-bottom: 18px; font-size: 13.5px; color: var(--muted);
    }}
    .note-box strong {{ color: var(--ink); font-weight: 600; }}
    .note-box ul {{ margin: 6px 0 0 18px; padding: 0; }}
    .note-box li {{ margin-bottom: 4px; }}
    .verify-box {{
      background: var(--surface); border: 1px solid var(--border); border-radius: 4px;
      padding: 14px 18px; margin-bottom: 26px; font-size: 13.5px; color: var(--muted);
    }}
    .verify-box pre {{
      background: var(--bg); border: 1px solid var(--border); padding: 10px 12px; overflow-x: auto;
      font-size: 12.5px; line-height: 1.5; margin: 8px 0 0; color: var(--ink);
    }}
    .tier-summary {{
      display: grid; grid-template-columns: repeat(auto-fit, minmax(210px, 1fr));
      gap: 12px; margin-bottom: 24px;
    }}
    .tier-card {{
      background: var(--surface); border: 1px solid var(--border); border-radius: 4px;
      padding: 12px 14px; font-size: 13px; color: var(--muted);
    }}
    .tier-card strong {{ display: block; color: var(--ink); font-size: 14px; margin-bottom: 4px; }}
    .tier-card.t0 {{ border-top: 3px solid var(--dk); background: #fffdf7; }}
    .tier-card.t1 {{ border-top: 3px solid var(--ssr); }}
    .tier-card.t2 {{ border-top: 3px solid var(--accent); }}
    .tier-card.t3 {{ border-top: 3px solid var(--faint); }}
    .flagship-list, .paper-list {{ display: flex; flex-direction: column; gap: 12px; }}
    .paper {{ background: var(--surface); border: 1px solid var(--border); border-radius: 4px; padding: 16px 18px; }}
    .dk-card {{ border-left: 3px solid var(--dk); background: #fffefb; }}
    .flagship-card {{ border-left: 3px solid var(--ssr); }}
    .paper[hidden] {{ display: none; }}
    .paper-top {{ display: flex; flex-wrap: wrap; align-items: center; gap: 7px; margin-bottom: 6px; }}
    .pid {{ font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; font-size: 12.5px; color: var(--ink); font-weight: 600; }}
    .tag {{ font-size: 11.5px; padding: 1px 7px; border-radius: 3px; font-weight: 500; }}
    .tag-dk {{ background: var(--dk-soft); color: var(--dk); font-weight: 600; }}
    .tag-proof {{ background: var(--accent-soft); color: var(--accent); }}
    .tag-disproof {{ background: var(--disproof-soft); color: var(--disproof); }}
    .tag-cat {{ background: #f5f5f4; color: var(--muted); }}
    .tag-ssr {{ background: var(--ssr-soft); color: var(--ssr); font-weight: 600; }}
    .tag-sr {{ background: var(--sr-soft); color: var(--sr); font-weight: 600; }}
    .tag-tier2 {{ background: var(--accent-soft); color: var(--accent); }}
    .tag-tier3 {{ background: #f5f5f4; color: var(--faint); }}
    .ci-badge-link {{ display: inline-flex; align-items: center; }}
    .paper-stats {{ margin-left: auto; font-size: 12px; color: var(--faint); font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; }}
    .paper-title {{ font-family: Georgia, "Noto Serif SC", serif; font-size: 15.5px; font-weight: 600; margin: 4px 0; color: var(--ink); line-height: 1.45; }}
    .paper-zh {{ font-size: 13.5px; color: #44403c; margin: 0 0 8px; }}
    .audit-meta {{
      font-size: 12.5px; color: var(--muted); background: #fafaf9;
      border: 1px solid var(--border); border-radius: 3px; padding: 8px 10px; margin-bottom: 8px;
      line-height: 1.55;
    }}
    .stmt-details {{ margin: 0 0 10px; font-size: 12.5px; }}
    .stmt-details summary {{ cursor: pointer; color: var(--accent); font-weight: 500; user-select: none; }}
    .tech-note {{ margin: 6px 0; color: var(--muted); }}
    .lean-code {{
      background: #1c1917; color: #f5f5f4; padding: 10px 12px; border-radius: 4px;
      overflow-x: auto; font-size: 12px; line-height: 1.5; margin: 6px 0 0;
      font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace;
    }}
    .scope-line {{ font-size: 12.5px; color: var(--muted); margin: 0 0 10px; line-height: 1.5; }}
    .scope-caveat {{ background: var(--caveat-bg); color: var(--caveat); padding: 5px 8px; border-radius: 3px; border: 1px solid #fde68a; }}
    .paper-links {{ display: flex; flex-wrap: wrap; gap: 12px; align-items: center; font-size: 13px; }}
    .paper-links a {{ color: var(--accent); text-decoration: none; }}
    .paper-links a:hover {{ text-decoration: underline; }}
    .bib-btn {{ border: 1px solid var(--border); background: var(--bg); color: var(--muted); padding: 2px 8px; border-radius: 3px; font-size: 12px; cursor: pointer; }}
    .bib-btn:hover {{ border-color: var(--accent); color: var(--accent); }}
    .controls {{ display: flex; flex-direction: column; gap: 10px; margin: 14px 0 14px; }}
    .search-row {{ display: flex; flex-wrap: wrap; gap: 10px; align-items: center; }}
    .search-input {{
      flex: 1 1 240px; padding: 8px 12px; border: 1px solid var(--border);
      background: var(--surface); color: var(--ink); font-size: 14px; border-radius: 4px; outline: none;
    }}
    .search-input:focus {{ border-color: var(--accent); }}
    .tier-toggle, .kind-toggle {{ display: inline-flex; border: 1px solid var(--border); border-radius: 4px; overflow: hidden; background: var(--surface); flex-wrap: wrap; }}
    .tier-btn, .kind-btn {{ border: 0; background: transparent; color: var(--muted); padding: 7px 10px; font-size: 12.5px; cursor: pointer; }}
    .tier-btn + .tier-btn, .kind-btn + .kind-btn {{ border-left: 1px solid var(--border); }}
    .tier-btn.active, .kind-btn.active {{ background: var(--accent-soft); color: var(--accent); font-weight: 600; }}
    .cats {{ display: flex; flex-wrap: wrap; gap: 6px; }}
    .cat-btn {{
      border: 1px solid var(--border); background: var(--surface); color: var(--muted);
      padding: 4px 10px; border-radius: 3px; font-size: 12.5px; cursor: pointer;
    }}
    .cat-btn.active {{ border-color: var(--accent); background: var(--accent-soft); color: var(--accent); font-weight: 600; }}
    .count-line {{ font-size: 13px; color: var(--faint); margin-bottom: 12px; }}
    section.members {{ margin-top: 44px; padding-top: 24px; border-top: 1px solid var(--border); }}
    .member-grid {{ display: grid; grid-template-columns: repeat(auto-fill, minmax(240px, 1fr)); gap: 8px 16px; margin-top: 12px; font-size: 13.5px; }}
    .member-item {{ padding: 8px 10px; background: var(--surface); border: 1px solid var(--border); border-radius: 3px; display: flex; justify-content: space-between; align-items: center; gap: 8px; }}
    .member-item a {{ color: var(--accent); text-decoration: none; font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; font-size: 12px; }}
    .member-item a:hover {{ text-decoration: underline; }}
    footer {{ margin-top: 40px; padding-top: 18px; border-top: 1px solid var(--border); font-size: 12.5px; color: var(--faint); display: flex; flex-wrap: wrap; justify-content: space-between; gap: 8px; }}
    footer a {{ color: var(--muted); }}
    .modal-backdrop {{ position: fixed; inset: 0; background: rgba(28, 25, 23, 0.45); display: none; align-items: center; justify-content: center; padding: 20px; z-index: 50; }}
    .modal-backdrop.open {{ display: flex; }}
    .modal {{ background: var(--surface); border: 1px solid var(--border); border-radius: 5px; max-width: 680px; width: 100%; padding: 18px 20px; }}
    .modal-head {{ display: flex; justify-content: space-between; align-items: center; margin-bottom: 10px; }}
    .modal pre {{ background: var(--bg); border: 1px solid var(--border); padding: 12px; overflow-x: auto; font-size: 12.5px; line-height: 1.5; margin: 0 0 12px; }}
    .modal-actions {{ display: flex; justify-content: flex-end; gap: 8px; }}
    .btn {{ border: 1px solid var(--border); background: var(--surface); color: var(--ink); padding: 6px 12px; border-radius: 3px; font-size: 13px; cursor: pointer; }}
    .btn-primary {{ background: var(--accent); border-color: var(--accent); color: #fff; }}
  </style>
</head>
<body>
  <div class="wrap">
    <header>
      <h1>理塘学术俱乐部 · Litang Academic Club</h1>
      <p class="subtitle">AI 形式化验证 Harness 压测与 Lean 4 机械验证归档站（{data['total_papers']} 仓 · 业余兴趣项目）</p>
      <p class="intro">
        这是一个由几位朋友出于兴趣搭着玩的开源归档站（非正式学术研究机构），主要用来集中存放自研 <strong>AI 形式化验证 Harness</strong>（求解编排闭源，开源防作弊审计层与 12 项工程复盘见 <a href="https://github.com/h1neolzr7f/lean-harness-audit" target="_blank" rel="noopener"><code>lean-harness-audit</code></a>）的批量实测产出，现收录 <strong>{data['total_papers']} 个</strong>零 <code>sorry</code>、零 <code>native_decide</code>、仅依赖标准公理的 Lean 4 仓库（合计 <strong>{data['total_lean_lines']:,} 行</strong>代码、<strong>{data['total_pages']} 页</strong>配套手稿与 {data['total_papers']} 枚 Zenodo 归档时间戳）。
      </p>
      <p class="intro-en">
        Informal hobbyist archive storing {data['total_papers']} machine-verified Lean 4 + Mathlib outputs ({data['total_lean_lines']:,} LOC) produced by an LLM-driven formalization harness (open anti-cheat audit gate &amp; telemetry at <code>h1neolzr7f/lean-harness-audit</code>): {len(dk_flagships)} dual-kernel repos (Lean 4.34.1 + independent Rust <code>nanoda_bin</code>) + {oma_count} live GitHub-CI repos against third-party frozen MathOverflow/OEIS benchmark statements.
      </p>
      <div class="meta-bar">
        <span>分组归档：<strong>{len(dk_flagships)}</strong> 仓双内核验证 · <strong>{len(flagships)}</strong> 仓 OMA 较复杂题 · <strong>{len(formalizations)}</strong> 仓常规形式化 · <strong>{len(literal_notes)}</strong> 仓字面反例/备注</span>
        <span>Lean 4 总计：<strong>{data['total_lean_lines']:,}</strong> 行</span>
        <span>更新于 {esc(data['updated'])}</span>
        <a href="https://h1neolzr7f.github.io/lean-harness-audit/" target="_blank" rel="noopener">Harness 架构与审计看板</a>
        <a href="https://zenodo.org/communities/litang-academic-club/" target="_blank" rel="noopener">Zenodo 归档 ({data['total_papers']})</a>
        <a href="https://github.com/h1neolzr7f/litang-academic-club/actions" target="_blank" rel="noopener">总目录 CI</a>
        <a href="https://github.com/h1neolzr7f/litang-academic-club" target="_blank" rel="noopener">GitHub 索引仓</a>
        <a href="llms.txt">llms.txt</a>
        <a href="papers.json">papers.json</a>
      </div>
    </header>

    <div class="note-box">
      <strong>边界声明与验证局限（Scope &amp; Honest Limitations）：</strong>
      <ul>
        <li><strong>项目性质与 AI 披露</strong>：主要作者是软件/系统工程师，并非传统数学学者；俱乐部为朋友间兴趣小站。全部 Lean 4 证明均由自研自动化多 Agent Harness 驱动大模型协作产出，开源审计器见 <a href="https://github.com/h1neolzr7f/lean-harness-audit" target="_blank" rel="noopener"><code>lean-harness-audit</code></a>。</li>
        <li><strong>机器内核能证明什么、不能证明什么</strong>：Lean 4 + 独立 Rust <code>nanoda_bin</code> 双内核与 GitHub Actions CI <strong>仅保证「给定 <code>Challenge.lean</code> / 冻结声明之后的逻辑推导无误」</strong>（零 <code>sorry</code>、零 <code>native_decide</code>、仅标准公理）；<strong>不能自动证明</strong>人工或 AI 编写的 <code>Challenge.lean</code> 陈述与原文献公开问题 100% 等价——陈述忠实度仍需领域专业人士人工核对。</li>
        <li><strong>双内核验证集（{len(dk_flagships)} / {len(dk_flagships)} 仓 · Lean 4.34.1 + Rust <code>nanoda_bin</code>）</strong>：共 {dk_theorems} 条陈述在 <code>Challenge.lean</code> 仅 <code>import Mathlib</code>（零自定义 TCB 定义），均配锁版 <code>lake-manifest.json</code>、公网 GitHub Actions 重编译与 <code>palomar_audit.json</code>。</li>
        <li><strong>第三方基准验证集（{oma_count} / {oma_count} 仓 · Lean 4.33.1）</strong>：针对第三方 <code>lefttosolve2/open-math-agents</code> 冻结声明构建，全配公网 CI 与 <code>DEVIATIONS.md</code>；真正的外部人工验收以 <a href="https://github.com/lefttosolve2/open-math-agents/pulls/h1neolzr7f" target="_blank" rel="noopener">上游 PR 审阅结果</a> 为准，Zenodo DOI 仅作开放时间戳存档，未经传统数学期刊同行评审。</li>
      </ul>
    </div>

    <div class="tier-summary">
      <div class="tier-card t0">
        <strong>A 组 · 双内核验证集（{len(dk_flagships)} 仓）</strong>
        Lean 4.34.1 + Rust <code>nanoda_bin</code> 双内核归档证明（{dk_lines:,}L · {dk_theorems} 条纯 Mathlib 陈述），用作 Harness 高难度长证明压测；根目录 CI 仅跑目录与凭证审计，不重跑 Lean。
      </div>
      <div class="tier-card t1">
        <strong>B 组 · OMA 较复杂题（{len(flagships)} 仓）</strong>
        针对第三方 <code>open-math-agents</code> 冻结陈述中体量较大或原帖未答的 10 个条目，均附归档 Lean 4.33.1 工作流（Archived Lean workflow）与 <code>DEVIATIONS.md</code>。
      </div>
      <div class="tier-card t2">
        <strong>C 组 · OMA 常规形式化（{len(formalizations)} 仓）</strong>
        社区已有解答或细分领域已知结论的完整 Lean 4 机械化实现。
      </div>
      <div class="tier-card t3">
        <strong>D 组 · 字面反例与范围备注（{len(literal_notes)} 仓）</strong>
        针对基准库字面陈述偏差的反例、习题勘误或局部引理；均明确标注 <code>SCOPE CAVEAT</code>。
      </div>
    </div>

    <section id="verified-ai-systems">
      <h2>零、Verified AI Systems &amp; Errata Preprints（纯核心 Lean 4.36.0 系统验证与勘误预印本 · {len(SYSTEMS_PREPRINTS)} 篇）</h2>
      <p class="subtitle">独立于下方 43 篇 Mathlib 归档的 AI 系统工程预印本：采用零 Mathlib 纯核心 Lean 4.36.0 机检定理 + C99/AVX2 或 CUDA 同等工作量实测，配有独立 Google Scholar 摘要页、Zenodo DOI 与 <a href="{HF_SPACE_URL}" target="_blank" rel="noopener">Hugging Face 交互实验室</a>（非同行评审）。</p>
      <div class="flagship-list">
        {"".join(systems_cards)}
      </div>
    </section>

    <section id="dual-kernel">
      <h2>一、双内核验证集（A 组 · Lean 4.34.1 + Rust <code>nanoda_bin</code> · {len(dk_flagships)} 仓）</h2>
      <p class="subtitle">以下 {len(dk_flagships)} 仓共 {dk_theorems} 条陈述在纯 Mathlib <code>Challenge.lean</code>（零自定义 TCB）下声明，单趟通过 Lean 4.34.1 与独立 Rust <code>nanoda_bin</code> 双内核归档审计（合计 {dk_lines:,} 行；历史 Lean 编译对应原提交，合仓根工作流仅执行 Catalog audit，不自动重跑 Lean）；陈述与文献原题的等价性欢迎专业人士直接审阅 <code>Challenge.lean</code>。</p>
      <div class="flagship-list">
        {"".join(dk_cards)}
      </div>
    </section>

    <section id="highlights">
      <h2>二、OMA 第三方基准较高复杂度归档（B 组 · {len(flagships)} 仓 · Lean 4.33.1 归档工作流）</h2>
      <p class="subtitle">围绕 <code>lefttosolve2/open-math-agents</code> 第三方冻结声明完成的 10 个较大体量条目；每条均可展开核对冻结主定理签名、归档工作流定义（Archived Lean workflow）、根目录 Catalog audit 状态与 <code>DEVIATIONS.md</code>。</p>
      <div class="flagship-list">
        {"".join(flagship_cards)}
      </div>
    </section>

    <div class="verify-box" style="margin-top:26px;">
      <strong>零信任本地复核命令（Reproduce Locally）：</strong>无需信任本页任何文字，直接用开源审计器 + Lean 编译器本地核验：
      <pre>git clone https://github.com/h1neolzr7f/lean-harness-audit.git
git clone https://github.com/h1neolzr7f/litang-academic-club.git
python3 -m lean_audit audit-repo ../litang-academic-club/papers/sharp-ball-l1-cotype-lean   # 需在 lean-harness-audit 目录运行
cd litang-academic-club/papers/sharp-ball-l1-cotype-lean && lake exe cache get && lake build</pre>
    </div>

    <section id="archive">
      <h2>三、全部 {len(papers_sorted)} 仓完整归档（按分组与代码体量排序）</h2>
      <div class="controls">
        <div class="search-row">
          <input id="search" class="search-input" type="search" placeholder="按题号、关键词、定理名或 DOI 搜索（例如 Lieb-Robinson、AKLT、H(4,6)）…" />
          <div class="tier-toggle" role="group" aria-label="分组筛选">
            <button class="tier-btn active" data-tier="all" type="button">全部 ({len(papers)})</button>
            <button class="tier-btn" data-tier="dual_kernel_flagship" type="button">A 组双内核 ({len(dk_flagships)})</button>
            <button class="tier-btn" data-tier="flagship" type="button">B 组 OMA 重点 ({len(flagships)})</button>
            <button class="tier-btn" data-tier="formalization" type="button">C 组常规 ({len(formalizations)})</button>
            <button class="tier-btn" data-tier="literal_note" type="button">D 组范围备注 ({len(literal_notes)})</button>
          </div>
          <div class="kind-toggle" role="group" aria-label="类型筛选">
            <button class="kind-btn active" data-kind="all" type="button">全部</button>
            <button class="kind-btn" data-kind="proof" type="button">证明</button>
            <button class="kind-btn" data-kind="disproof" type="button">反例</button>
          </div>
        </div>
        <div class="cats" id="cat-bar">
          {"".join(cat_buttons)}
        </div>
      </div>

      <div class="count-line" id="count-line">显示 {len(papers_sorted)} / {len(papers_sorted)} 仓归档</div>
      <div class="paper-list" id="paper-list">
        {"".join(cards_html)}
      </div>
    </section>

    <section class="members">
      <details>
        <summary style="cursor:pointer;font-weight:700;font-size:15px;">归档共同参与者（兴趣小组 · Zenodo 元数据署名）</summary>
        <p class="subtitle" style="margin-top:8px;margin-bottom:0">
          注：本小站由几位熟人/朋友一起折腾着玩，并非正规学术机构；以下仅列出 Zenodo 归档记录中对应的笔名与 ORCID 元数据。
        </p>
        <div class="member-grid">
          {"".join(f'<div class="member-item"><span>{"<strong>"+esc(n)+"</strong>（维护）" if i==0 else esc(n)}</span><a href="https://orcid.org/{o}" target="_blank" rel="noopener">{o}</a></div>' for i,(n,o,_) in enumerate(MEMBERS))}
        </div>
      </details>
    </section>

    <footer>
      <span>理塘学术俱乐部（业余 AI 形式化验证归档）· 文本 CC-BY-4.0 / 代码 MIT</span>
      <span>
        <a href="https://h1neolzr7f.github.io/lean-harness-audit/" target="_blank" rel="noopener">Harness 审计看板</a> ·
        <a href="https://zenodo.org/communities/litang-academic-club/" target="_blank" rel="noopener">Zenodo ({data['total_papers']})</a> ·
        <a href="https://github.com/h1neolzr7f/litang-academic-club" target="_blank" rel="noopener">GitHub</a> ·
        <a href="llms.txt">llms.txt</a> ·
        <a href="papers.json">papers.json</a>
      </span>
    </footer>
  </div>

  <div class="modal-backdrop" id="bib-modal" role="dialog" aria-modal="true" aria-labelledby="bib-title">
    <div class="modal">
      <div class="modal-head">
        <strong id="bib-title">BibTeX 引用</strong>
        <button class="btn" id="bib-close" type="button">关闭</button>
      </div>
      <pre id="bib-content"></pre>
      <div class="modal-actions">
        <button class="btn btn-primary" id="bib-copy" type="button">复制 BibTeX</button>
      </div>
    </div>
  </div>

  <script>
    const PAPERS = {json.dumps({p["id"]: p for p in papers_sorted}, ensure_ascii=False)};
    let state = {{ tier: "all", cat: "all", kind: "all", q: "" }};

    function makeBib(p) {{
      const key = "litangking2026_" + p.id.replace(/[^a-zA-Z0-9]/g, "_");
      return `@misc{{${{key}},\\n` +
        `  author       = {{${{p.authors.join(" and ")}}}},\\n` +
        `  title        = {{{{${{p.title}}}}}},\\n` +
        `  month        = dec,\\n` +
        `  year         = 2026,\\n` +
        `  publisher    = {{Zenodo}},\\n` +
        `  version      = {{1.0.0}},\\n` +
        `  doi          = {{${{p.doi}}}},\\n` +
        `  url          = {{https://doi.org/${{p.doi}}}}\\n` +
        `}}`;
    }}

    function applyFilter() {{
      const q = state.q.trim().toLowerCase();
      let visible = 0;
      document.querySelectorAll("#paper-list .paper").forEach(el => {{
        const okTier = state.tier === "all" || el.dataset.tier === state.tier;
        const okCat = state.cat === "all" || el.dataset.cat === state.cat;
        const okKind = state.kind === "all" || el.dataset.kind === state.kind;
        const okQ = !q || (el.dataset.hay || "").includes(q);
        const show = okTier && okCat && okKind && okQ;
        el.hidden = !show;
        if (show) visible++;
      }});
      document.getElementById("count-line").textContent = `显示 ${{visible}} / {len(papers_sorted)} 篇预印本（按层级优先、Lean 4 体量降序）`;
    }}

    document.querySelectorAll(".tier-btn").forEach(btn => {{
      btn.addEventListener("click", () => {{
        state.tier = btn.dataset.tier;
        document.querySelectorAll(".tier-btn").forEach(b => b.classList.toggle("active", b === btn));
        applyFilter();
      }});
    }});
    document.querySelectorAll("#cat-bar .cat-btn").forEach(btn => {{
      btn.addEventListener("click", () => {{
        state.cat = btn.dataset.cat;
        document.querySelectorAll("#cat-bar .cat-btn").forEach(b => b.classList.toggle("active", b === btn));
        applyFilter();
      }});
    }});
    document.querySelectorAll(".kind-btn").forEach(btn => {{
      btn.addEventListener("click", () => {{
        state.kind = btn.dataset.kind;
        document.querySelectorAll(".kind-btn").forEach(b => b.classList.toggle("active", b === btn));
        applyFilter();
      }});
    }});
    document.getElementById("search").addEventListener("input", e => {{
      state.q = e.target.value;
      applyFilter();
    }});
    const modal = document.getElementById("bib-modal");
    document.querySelectorAll(".bib-btn").forEach(btn => {{
      btn.addEventListener("click", () => {{
        const p = PAPERS[btn.dataset.id];
        if (!p) return;
        document.getElementById("bib-title").textContent = `BibTeX · ${{p.id}}`;
        document.getElementById("bib-content").textContent = makeBib(p);
        document.getElementById("bib-copy").textContent = "复制 BibTeX";
        modal.classList.add("open");
      }});
    }});
    document.getElementById("bib-close").addEventListener("click", () => modal.classList.remove("open"));
    modal.addEventListener("click", e => {{ if (e.target === modal) modal.classList.remove("open"); }});
    document.getElementById("bib-copy").addEventListener("click", async () => {{
      await navigator.clipboard.writeText(document.getElementById("bib-content").textContent);
      document.getElementById("bib-copy").textContent = "已复制";
    }});
  </script>
</body>
</html>
"""
    with open(os.path.join(DOCS, "index.html"), "w", encoding="utf-8") as fp:
        fp.write(index_html)

    # 5. Build Agent-Audit-Ready docs/llms.txt
    llms = [
        "# Litang Academic Club (理塘学术俱乐部) — AI Formal-Verification Harness Archive Manifest",
        "",
        f"> Informal hobbyist archive of {data['total_papers']} Lean 4 + Mathlib outputs ({data['total_lean_lines']:,} LOC, {data['total_pages']} pages) generated by an automated LLM formalization harness (open anti-cheat audit gate & 12 failure modes at https://github.com/h1neolzr7f/lean-harness-audit). Not a formal research institute; not peer-reviewed.",
        "",
        "## Authoritative Machine-Verifiable Endpoints",
        "- Open Harness Audit Gate & Telemetry Dashboard: https://h1neolzr7f.github.io/lean-harness-audit/ (Code: https://github.com/h1neolzr7f/lean-harness-audit)",
        "- Online SSR Index (no JS required): https://h1neolzr7f.github.io/litang-academic-club/",
        "- Machine-Readable JSON Catalog: https://h1neolzr7f.github.io/litang-academic-club/papers.json",
        f"- Zenodo Archival Timestamps ({data['total_papers']} records): https://zenodo.org/communities/litang-academic-club/",
        "- Zenodo Public API (unauthenticated): https://zenodo.org/api/communities/litang-academic-club/records?size=25&page=1",
        f"- Catalog audit ({data['total_papers']}-entry metadata, SHA-256, archived certificates & configured Python checks; does not re-run Lean): {CATALOG_AUDIT_WORKFLOW}",
        "- External Third-Party Benchmark PRs (lefttosolve2/open-math-agents): https://github.com/lefttosolve2/open-math-agents/pulls/h1neolzr7f",
        "- Maintainer ORCID: https://orcid.org/0009-0004-8721-354X (litangking)",
        "",
        "## Honest Provenance & Verification Boundaries",
        "- Project Nature: Informal side-project archive created with friends to store empirical outputs of a private multi-agent Lean 4 proving harness; the maintainer is a systems/tooling engineer, not a traditional research mathematician.",
        f"- Archive Breakdown: {data['total_papers']} repos total = {len(dk_flagships)} Group-A Dual-Kernel Repos ({dk_lines:,} LOC Lean 4.34.1, {dk_theorems} pure-Mathlib statements) + {oma_count} Group B–D OMA Benchmark Repos ({oma_lines:,} LOC Lean 4.33.1, including {len(literal_notes)} literal-statement disproofs/caveat notes).",
        "- Critical Limitation (Logical Soundness != Literature Equivalence): Lean 4 + Rust nanoda_bin dual-kernel checking and public GitHub Actions CI prove ONLY that the formal proof is logically sound given `Challenge.lean` (0 sorry, 0 native_decide, standard axioms `{propext, Classical.choice, Quot.sound}`). They do NOT automatically certify that `Challenge.lean` matches the exact intended scope of an open literature problem; external specialist review is required for statement fidelity.",
        "- External Review Yardstick: Self-archived Zenodo DOIs serve only as immutable archival timestamps. Meaningful external validation comes from third-party benchmark PR review (e.g. lefttosolve2/open-math-agents) and independent inspection of `Challenge.lean`.",
        "",
        "## Verified AI Systems & Errata Preprints (Standalone Pure Lean 4.36.0 Core + Systems Benchmarks)",
        f"- Live Interactive Lab (Hugging Face Space): {HF_SPACE_URL}",
        "",
    ]
    for idx, sp in enumerate(SYSTEMS_PREPRINTS, 1):
        extra_txt = "".join(f" | {lbl}: {u}" for lbl, u in sp.get("extra_links", []))
        llms.append(
            f"### S.{idx}. [{sp['id']}] ({sp['badge_label']}, v{sp['version']}, {sp['date']})\n"
            f"- Title: {sp['title']}\n"
            f"- Scholar Landing Page: {sp['page_url']}\n"
            f"- DOI: https://doi.org/{sp['doi']} | Zenodo Record: {sp['zenodo_url']} | Direct PDF: {sp['pdf_url']}\n"
            f"- GitHub: {sp['github_url']}{extra_txt} | Interactive Lab: {HF_SPACE_URL}\n"
            f"- Abstract: {sp['abstract']}\n"
            f"- Keywords: {', '.join(sp['keywords'])}\n"
        )

    llms += [
        f"## Group A: Dual-Kernel Verified Stress-Test Set ({len(dk_flagships)} Repos — Lean 4.34.1 + Rust nanoda_bin, Pure Mathlib TCB)",
        "",
    ]
    for idx, p in enumerate(dk_flagships, 1):
        llms.append(
            f"### 0.{idx}. [{p['id']}] ({p['kind']}, {p['lean_lines']}L Lean 4.34.1, {p.get('headline_theorem_count',0)} theorems, {p['pages']}p, dual-kernel {p.get('palomar_duration_sec',0)}s)\n"
            f"- Title: {p['title']}\n"
            f"- Status: {p['source_status']}\n"
            f"- Pure-Mathlib TCB: `Challenge.lean` (SHA-256: `{p['challenge_sha256']}`)\n"
            f"- Scope Audit: {p['scope_audit']}\n"
            f"- Proof Technique: {p['proof_technique_en']}\n"
            f"- DOI: https://doi.org/{p['doi']} | Zenodo JSON API (no browser PoW): https://zenodo.org/api/records/{p['zenodo_id']} | PDF Mirror: {p['pdf_url']}\n"
            f"- GitHub: {p['github_url']} | Catalog audit: {CATALOG_AUDIT_WORKFLOW} | Palomar Audit: {paper_blob_url(p, p['palomar_audit_file'])}\n"
            f"- Headline Declarations:\n```lean\n{p['statement_lean']}\n```\n"
        )

    llms += [
        f"## Tier 1: OMA Selected Highlights ({len(flagships)} Papers — Archived Lean 4.33.1 Workflow + DEVIATIONS.md)",
        "",
    ]
    for idx, p in enumerate(flagships, 1):
        llms.append(
            f"### {idx}. [{p['id']}] ({p['novelty_category']}, {p['kind']}, {p['lean_lines']}L Lean 4.33.1, {p['pages']}p)\n"
            f"- Title: {p['title']}\n"
            f"- Source Problem: {p['source_url']} ({p['source_status']})\n"
            f"- Third-Party Frozen Statement: `{p['statement_file']}` by {p['statement_author']}\n"
            f"- Scope / Deviations Audit: {p['scope_audit']}\n"
            f"- Proof Technique: {p['proof_technique_en']}\n"
            f"- Archived Lean workflow: {p['lean_ci_workflow']} | Catalog audit: {CATALOG_AUDIT_WORKFLOW} | DEVIATIONS.md: {p['deviations_url']}\n"
            f"- DOI: https://doi.org/{p['doi']} | GitHub: {p['github_url']} | Upstream PR: {p['upstream_pr']}\n"
            f"- Proof SHA-256: `{p['lean_sha256']}` | Frozen Statement SHA-256: `{p.get('statement_sha256', '')}`\n"
            f"- Frozen Lean 4 Main Theorem:\n```lean\n{p['statement_lean']}\n```\n"
        )

    llms += [
        f"## Tier 2: Substantial Formalizations & Community Proof Mechanizations ({len(formalizations)} Papers)",
        "",
    ]
    for idx, p in enumerate(formalizations, 1):
        llms.append(
            f"{idx}. [{p['id']}] ({p['kind']}, {p['lean_lines']}L Lean, {p['pages']}p) {p['title']}\n"
            f"   - Source Status: {p['source_status']} | Author: {p['statement_author']}\n"
            f"   - Scope Audit: {p['scope_audit']}\n"
            f"   - DOI: https://doi.org/{p['doi']} | GitHub: {p['github_url']} | Archived Lean workflow: {p['lean_ci_workflow']}"
        )

    llms += [
        "",
        f"## Tier 3: Literal-Statement Disproofs, Textbook Errata & Technical Notes ({len(literal_notes)} Papers)",
        "HONESTY NOTICE: These entries refute literal benchmark formalizations (some differing from original forum intent, explicitly marked SCOPE CAVEAT), document textbook errata, or verify narrow algorithmic/conditional lemmas.",
        "",
    ]
    for idx, p in enumerate(literal_notes, 1):
        llms.append(
            f"{idx}. [{p['id']}] ({p['kind']}, {p['lean_lines']}L Lean, {p['pages']}p) {p['title']}\n"
            f"   - Scope Audit: {p['scope_audit']}\n"
            f"   - DOI: https://doi.org/{p['doi']} | GitHub: {p['github_url']} | Archived Lean workflow: {p['lean_ci_workflow']}"
        )

    with open(os.path.join(DOCS, "llms.txt"), "w", encoding="utf-8") as fp:
        fp.write("\n".join(llms) + "\n")

    # 6. Build docs/sitemap.xml, docs/robots.txt, and IndexNow key file
    upd = max(data["updated"], max(sp["date"] for sp in SYSTEMS_PREPRINTS))
    sys_urls = "".join(
        f'  <url><loc>{sp["page_url"]}</loc><lastmod>{sp["date"]}</lastmod></url>\n'
        for sp in SYSTEMS_PREPRINTS
    )
    sitemap = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        f'  <url><loc>https://h1neolzr7f.github.io/litang-academic-club/</loc><lastmod>{upd}</lastmod></url>\n'
        f'{sys_urls}'
        f'  <url><loc>https://h1neolzr7f.github.io/litang-academic-club/llms.txt</loc><lastmod>{upd}</lastmod></url>\n'
        f'  <url><loc>https://h1neolzr7f.github.io/litang-academic-club/papers.json</loc><lastmod>{upd}</lastmod></url>\n'
        '</urlset>\n'
    )
    with open(os.path.join(DOCS, "sitemap.xml"), "w", encoding="utf-8") as fp:
        fp.write(sitemap)
    with open(os.path.join(DOCS, "robots.txt"), "w", encoding="utf-8") as fp:
        fp.write("User-agent: *\nAllow: /\nSitemap: https://h1neolzr7f.github.io/litang-academic-club/sitemap.xml\n")
    with open(os.path.join(DOCS, f"{INDEXNOW_KEY}.txt"), "w", encoding="utf-8") as fp:
        fp.write(INDEXNOW_KEY)

    # 7. Rebuild README.md with calm, honest Harness-archive structure
    rm = [
        "# 理塘学术俱乐部 · Litang Academic Club",
        "",
        f"[![Catalog audit]({CATALOG_AUDIT_BADGE})]({CATALOG_AUDIT_WORKFLOW})",
        "[![Harness Audit Gate](https://img.shields.io/badge/Harness-Open%20Audit%20Gate-0284c7.svg)](https://github.com/h1neolzr7f/lean-harness-audit)",
        f"[![Zenodo Archive](https://img.shields.io/badge/Zenodo-Archive%20({data['total_papers']})-1682d4.svg)](https://zenodo.org/communities/litang-academic-club/)",
        "[![Online Index](https://img.shields.io/badge/Index-GitHub%20Pages-2f6f4e.svg)](https://h1neolzr7f.github.io/litang-academic-club/)",
        "[![License: CC BY 4.0](https://img.shields.io/badge/Preprints-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)",
        "[![License: MIT](https://img.shields.io/badge/Code-MIT-blue.svg)](https://opensource.org/licenses/MIT)",
        "",
        f"这里是几位朋友出于兴趣一起搭着玩的 **Lean 4 形式化验证归档站**（非正式学术机构），主要用来集中存放自研 **AI 形式化验证 Harness** 的批量实测产出，现将全部 **{data['total_papers']} 篇**零 `sorry`、零 `native_decide` 的成果统一收拢于本单仓 [`papers/`](papers/) 目录下（合计 **{data['total_lean_lines']:,} 行** Lean 4 代码、**{data['total_pages']} 页**配套手稿与 {data['total_papers']} 枚 Zenodo 归档时间戳）。",
        "",
        "> **📦 预印本读者指引（Monorepo Archive）**：如果你是从 Zenodo 预印本 / DOI 或外部链接寻找原独立仓库，原 43 个零散仓已统一合并进本仓 [`papers/<原仓库名>/`](papers/) 目录（含完整 Lean 源码、PDF、SHA-256 与审计报告），直接在本页下表或 `papers/` 检索即可。",
        "",
        f"<sub>Informal hobbyist archive storing {data['total_papers']} machine-checked Lean 4 + Mathlib outputs ({data['total_lean_lines']:,} LOC) produced by an automated LLM formalization harness (open anti-cheat verifier &amp; failure-mode notes at <code>h1neolzr7f/lean-harness-audit</code>). Not a formal research institute; not peer-reviewed.</sub>",
        "",
        "- **Harness 开源防作弊审计层与遥测看板**：[lean-harness-audit 源码](https://github.com/h1neolzr7f/lean-harness-audit) · [架构与遥测看板](https://h1neolzr7f.github.io/lean-harness-audit/) · [12 项工程翻车复盘](https://github.com/h1neolzr7f/lean-harness-audit/blob/main/docs/FAILURE_MODES.md)",
        "- **在线检索页**：[h1neolzr7f.github.io/litang-academic-club](https://h1neolzr7f.github.io/litang-academic-club/) · [llms.txt](https://h1neolzr7f.github.io/litang-academic-club/llms.txt) · [papers.json](https://h1neolzr7f.github.io/litang-academic-club/papers.json)",
        f"- **Zenodo 时间戳归档（{data['total_papers']} 条）**：[zenodo.org/communities/litang-academic-club](https://zenodo.org/communities/litang-academic-club/)",
        "- **第三方上游审阅入口**：[lefttosolve2/open-math-agents PRs](https://github.com/lefttosolve2/open-math-agents/pulls/h1neolzr7f)（当前处于 `open` 待审队列，以此作为真正的外部同行审阅准绳）",
        "- **维护联系**：`litangking`（ORCID: [0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X) · `dinglitangking@gmail.com`）",
        "",
        "## 边界声明与已知局限（Scope & Honest Limitations）",
        "",
        "- **项目背景与 AI 披露**：维护者是系统与 AI 工具链工程师，并非传统数学研究者；本仓全部 Lean 4 代码与手稿均由自研闭源多 Agent 求解 Harness 驱动大模型协作产出，开源审计器见 [`lean-harness-audit`](https://github.com/h1neolzr7f/lean-harness-audit)。",
        "- **机器内核能保证什么、不能保证什么**：Lean 4 与独立 Rust `nanoda_bin` 双内核及 GitHub Actions CI **仅保证「给定 `Challenge.lean` / 冻结声明后的形式化推导逻辑无误」**（零 `sorry`、零 `native_decide`、仅 `{propext, Classical.choice, Quot.sound}`）；**无法自动保证**形式化陈述与文献原始公开问题 100% 等价——陈述忠实度仍需领域专业人士人工核验。",
        "- **公开验证与外部准绳**：",
        f"  1. **A 组双内核验证集（{len(dk_flagships)} / {len(dk_flagships)} 仓 · Lean 4.34.1 + Rust `nanoda_bin`）**：{dk_theorems} 条陈述在 `Challenge.lean` 仅 `import Mathlib`（零自定义 TCB），均配锁版 `lake-manifest.json` 与归档的 `palomar_audit.json`（历史 Lean 运行对应当时提交；合仓根 CI 不自动重跑 Lean）。",
        f"  2. **B–D 组第三方 OMA 基准（{oma_count} / {oma_count} 仓 · Lean 4.33.1）**：目标陈述 `lean/OMAStatements/S_*.lean` 由第三方预先冻结，各条目保留归档 Lean 工作流定义（`Archived Lean workflow`）与 `DEVIATIONS.md`（其中 D 组 {len(literal_notes)} 仓明确标注 `SCOPE CAVEAT`）。",
        f"  3. **目录审计（Catalog audit）**：[`verify-catalog.yml`](.github/workflows/verify-catalog.yml) 校验全部 {data['total_papers']} 条 Zenodo 记录在线状态、归档 SHA-256、零禁用词扫描与配置的 Python 检查；**该工作流不重跑 Lean 编译器**，只有提供匹配提交的 Lean 运行链接时才表示 Lean 已重跑。",
        "- **非期刊同行评审**：Zenodo DOI 仅作为开放时间戳备份，所有条目均未经传统数学期刊同行评审。",
        "",
        "---",
        "",
        "## Verified AI Systems & Errata Preprints（纯核心 Lean 4.36.0 系统验证与勘误预印本）",
        "",
        f"以下 {len(SYSTEMS_PREPRINTS)} 篇独立系统工程预印本采用纯核心 Lean 4.36.0（零 Mathlib）+ CUDA / C99+AVX2 实测，并配有 [Hugging Face 交互实验室]({HF_SPACE_URL}) 与独立 Google Scholar 摘要页（独立于下方 43 篇 Mathlib 归档）：",
        "",
        "| 预印本 | 核心结论与验证规模 | DOI / Scholar 页 / 仓库 / PDF |",
        "| :--- | :--- | :--- |",
    ]
    for sp in SYSTEMS_PREPRINTS:
        extra_md = "".join(f" · [{lbl}]({u})" for lbl, u in sp.get("extra_links", []))
        rm.append(
            f"| **{sp['short_zh']}** (`v{sp['version']}`) | {sp['summary_zh']} | "
            f"[Scholar 页]({sp['page_url']}) · [PDF]({sp['pdf_url']}) · "
            f"[DOI: {sp['doi']}](https://doi.org/{sp['doi']}) · [GitHub]({sp['github_url']}){extra_md} |"
        )
    rm += [
        "",
        "---",
        "",
        f"## A 组 · 双内核验证集（Lean 4.34.1 + Rust `nanoda_bin` · {len(dk_flagships)} 仓）",
        "",
        f"用作 Harness 长证明与防作弊双内核流水线的压力测试集，共 **{dk_theorems} 条纯 Mathlib 陈述**、**{dk_lines:,} 行** Lean 4.34.1 代码（每仓均可直接查阅 `Challenge.lean` 核对陈述范围）：",
        "",
        "| 编号 | 领域 | 形式化内容与范围说明 | 规模与双内核耗时 | 归档 / 仓库 / 审计 |",
        "| :--- | :--- | :--- | :-: | :--- |",
    ]
    for r in dk_flagships:
        pa_url = paper_blob_url(r, r["palomar_audit_file"])
        ch_url = paper_blob_url(r, "Challenge.lean")
        rm.append(
            f"| `{r['id']}` | {r['category_zh']} | {r['summary_zh']} | "
            f"{r['lean_lines']:,}L · {r.get('headline_theorem_count',0)} 定理 · {r['pages']}p (`{r.get('palomar_duration_sec',0)}s`) | "
            f"[Zenodo]({r['zenodo_url']}) · [Repo]({r['github_url']}) · [Challenge]({ch_url}) · [Audit]({pa_url}) |"
        )

    rm += [
        "",
        "```bash",
        "# 零信任本地复核示例（用开源 lean-harness-audit 预检 + Lean 编译器重编译）",
        "git clone https://github.com/h1neolzr7f/lean-harness-audit.git",
        "git clone https://github.com/h1neolzr7f/litang-academic-club.git",
        "(cd lean-harness-audit && python3 -m lean_audit audit-repo ../litang-academic-club/papers/sharp-ball-l1-cotype-lean)",
        "cd litang-academic-club/papers/sharp-ball-l1-cotype-lean && lake exe cache get && lake build",
        "```",
        "",
        "---",
        "",
        f"## B 组 · OMA 第三方基准较高复杂度归档（{len(flagships)} 仓）",
        "",
        "针对第三方 `lefttosolve2/open-math-agents` 冻结陈述中体量较大或原帖尚无回答的 10 个条目，每条均附归档 Lean 4.33.1 工作流（`Archived Lean workflow`）与 `DEVIATIONS.md`；绿标对应根目录 `Catalog audit`（不重跑 Lean）。",
        "",
        "| 题号 | 类型 | 摘要与范围说明 | 第三方声明作者 | 规模 | Catalog audit / 归档工作流 | 归档 / 审计 |",
        "| :--- | :-: | :--- | :--- | :-: | :-: | :--- |",
    ]
    for r in flagships:
        kzh = "反例" if r["kind"] == "disproof" else "证明"
        tag = "开放题" if r["novelty_category"] == "original_open_problem" else "长证明"
        badge = f"[![Catalog audit]({CATALOG_AUDIT_BADGE})]({CATALOG_AUDIT_WORKFLOW}) · [Archived Lean workflow]({r['lean_ci_workflow']})"
        rm.append(
            f"| [`{r['id']}`]({r['source_url']}) | {tag}·{kzh} | {r['summary_zh']} | `{r['statement_author']}` | "
            f"{r['lean_lines']:,}L · {r['pages']}p | {badge} | "
            f"[Zenodo]({r['zenodo_url']}) · [Repo]({r['github_url']}) · [DEVIATIONS]({r['deviations_url']}) |"
        )

    rm += [
        "",
        "---",
        "",
        f"## C 组 · OMA 常规形式化归档（{len(formalizations)} 仓）",
        "",
        "原题在社区已有回答、评论区已有思路或属领域已知事实，本组记录无 `sorry` 的 Lean 4 机械化实现。",
        "",
        "| 题号 | 类型 | 内容简述 | 声明作者 | 规模 | Catalog audit / 归档工作流 | 归档 / 仓库 / 审计 |",
        "| :--- | :-: | :--- | :--- | :-: | :-: | :--- |",
    ]
    for r in formalizations:
        kzh = "反例" if r["kind"] == "disproof" else "证明"
        badge = f"[![Catalog audit]({CATALOG_AUDIT_BADGE})]({CATALOG_AUDIT_WORKFLOW}) · [Archived Lean workflow]({r['lean_ci_workflow']})"
        rm.append(
            f"| [`{r['id']}`]({r['source_url']}) | {kzh} | {r['summary_zh']} | `{r['statement_author']}` | "
            f"{r['lean_lines']:,}L · {r['pages']}p | {badge} | [Zenodo]({r['zenodo_url']}) · [Repo]({r['github_url']}) · [DEVIATIONS]({r['deviations_url']}) |"
        )

    rm += [
        "",
        "---",
        "",
        f"## D 组 · 字面陈述反例与范围备注（{len(literal_notes)} 仓）",
        "",
        "> **诚实说明**：以下条目主要针对基准库中既有的**字面形式化陈述**（部分与原帖意图存在范围差异，均以 `SCOPE CAVEAT` 明确标注）、教材习题勘误或局部引理验证，仅作完整实验记录。",
        "",
        "| 题号 | 类型 | 内容与范围限定说明 | 规模 | Catalog audit / 归档工作流 | 归档 / 仓库 / 审计 |",
        "| :--- | :-: | :--- | :-: | :-: | :--- |",
    ]
    for r in literal_notes:
        kzh = "反例" if r["kind"] == "disproof" else "证明"
        badge = f"[![Catalog audit]({CATALOG_AUDIT_BADGE})]({CATALOG_AUDIT_WORKFLOW}) · [Archived Lean workflow]({r['lean_ci_workflow']})"
        rm.append(
            f"| [`{r['id']}`]({r['source_url']}) | {kzh} | {r['summary_zh']}（<sub>{r['scope_audit']}</sub>） | "
            f"{r['lean_lines']:,}L · {r['pages']}p | {badge} | [Zenodo]({r['zenodo_url']}) · [Repo]({r['github_url']}) · [DEVIATIONS]({r['deviations_url']}) |"
        )

    rm += [
        "",
        "<details>",
        "<summary><strong>归档共同参与者（兴趣小组 · Zenodo 元数据署名）</strong></summary>",
        "",
        "本仓为几位朋友一起折腾着玩的业余项目，以下仅列出 Zenodo 归档记录中对应的笔名与 ORCID 元数据：",
        "",
        "| 署名 | ORCID | 备注 |",
        "| :--- | :--- | :--- |",
    ]
    for n, o, note in MEMBERS:
        rm.append(f"| `{n}` | [{o}](https://orcid.org/{o}) | {note} |")
    rm += [
        "",
        "</details>",
        "",
        "## 许可",
        "",
        "- 配套手稿与文字说明采用 [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/) 许可；Lean 4 源码、验证脚本与本索引站代码采用 [MIT](LICENSE) 许可。",
        "",
    ]
    with open(os.path.join(ROOT, "README.md"), "w", encoding="utf-8") as fp:
        fp.write("\n".join(rm))

    print(
        f"Built 4-tier SSR docs/index.html, llms.txt, sitemap.xml, robots.txt, and README.md "
        f"(T0={len(dk_flagships)}, T1={len(flagships)}, T2={len(formalizations)}, T3={len(literal_notes)}, Total={len(papers_sorted)})."
    )


if __name__ == "__main__":
    build()
