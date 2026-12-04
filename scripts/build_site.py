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
                "@type": "ResearchOrganization",
                "@id": "https://h1neolzr7f.github.io/litang-academic-club/#org",
                "name": "Litang Academic Club",
                "alternateName": "理塘学术俱乐部",
                "url": "https://h1neolzr7f.github.io/litang-academic-club/",
                "sameAs": [
                    "https://zenodo.org/communities/litang-academic-club/",
                    "https://github.com/h1neolzr7f/litang-academic-club",
                    "https://orcid.org/0009-0004-8721-354X",
                ],
                "description": (
                    "Independent formalization group archiving machine-checked Lean 4 + Mathlib proofs: "
                    f"{len(dk_flagships)} dual-kernel + live GitHub CI verified (Lean 4.34.1 + Rust nanoda_bin) pure-Mathlib flagships in quantum many-body physics "
                    "and metric geometry, plus 37 live-CI verified Lean 4.33.1 solutions against third-party frozen MathOverflow/OEIS statements."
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
        ],
    }

    # 3A. Render Tier 0 Dual-Kernel Flagship Cards
    dk_cards = []
    for p in dk_flagships:
        is_dis = p["kind"] == "disproof"
        pa_url = f"{p['github_url']}/blob/main/{p['palomar_audit_file']}"
        ch_url = f"{p['github_url']}/blob/main/Challenge.lean"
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
            f'<a href="{esc(p["lean_ci_workflow"])}" target="_blank" rel="noopener" class="ci-badge-link">'
            f'<img src="{esc(p["lean_ci_badge"])}" alt="Lean 4 Kernel CI" height="18" loading="lazy" /></a>'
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
            f'    <a href="{esc(p["lean_ci_workflow"])}" target="_blank" rel="noopener">Lean 4 内核 CI 日志</a>\n'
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
            pa_url = f"{p['github_url']}/blob/main/{p['palomar_audit_file']}"
            ci_link = f'<a href="{esc(pa_url)}" target="_blank" rel="noopener">双内核审计</a>'
            dev_link = f'<a href="{esc(p["github_url"])}/blob/main/Challenge.lean" target="_blank" rel="noopener">Challenge.lean</a>'
            sha_short = (p.get("challenge_sha256") or "")[:12]
        else:
            ci_link = (
                f'<a href="{esc(p["lean_ci_workflow"])}" target="_blank" rel="noopener">Lean 4 CI</a>'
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
  <meta name="description" content="理塘学术俱乐部（Litang Academic Club）在 Lean 4 + Mathlib 下完成的 {len(dk_flagships)} 篇双内核 + 公网 CI 认证旗舰（Lean 4.34.1 + Rust nanoda_bin）与 37 篇公网内核 CI 基准证明（总计 {data['total_papers']} 篇 Zenodo DOI，{data['total_lean_lines']:,} 行零 sorry Lean 4）。" />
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
      <p class="subtitle">Lean 4 + Mathlib 双内核认证与公网 CI 形式化数学分层索引档案（42 枚 Zenodo DOI）</p>
      <p class="intro">
        这是一个独立的形式化数学研究与开源归档总站，共收录 <strong>{data['total_papers']} 篇</strong>零 <code>sorry</code>、零 <code>native_decide</code>、仅依赖标准公理的 Lean 4 + Mathlib 成果（合计 <strong>{data['total_lean_lines']:,} 行</strong> Lean 4 代码、<strong>{data['total_pages']} 页</strong>开放预印本 PDF、<strong>42 枚永久 Zenodo DOI</strong>）：包含 <strong>Tier 0 的 {len(dk_flagships)} 篇双内核认证旗舰（Lean 4.34.1 + 独立 Rust <code>nanoda_bin</code>，覆盖量子多体局域性/质量间隙与度量几何，{dk_theorems} 条纯 Mathlib 主定理）</strong>，以及 <strong>Tier 1–3 的 {oma_count} 篇第三方冻结声明公网 CI 证明（Lean 4.33.1 + <code>DEVIATIONS.md</code> 审计）</strong>。
      </p>
      <p class="intro-en">
        Curated four-tier archive of {data['total_papers']} Lean 4 + Mathlib formalizations ({data['total_lean_lines']:,} LOC, {data['total_papers']} Zenodo DOIs): {len(dk_flagships)} dual-kernel certified flagships (Lean 4.34.1 + independent Rust <code>nanoda_bin</code>, pure-Mathlib TCB) in quantum many-body physics and metric geometry, plus {oma_count} live GitHub-CI verified proofs/disproofs against third-party frozen MathOverflow/OEIS statements.
      </p>
      <div class="meta-bar">
        <span>分层归档：<strong>{len(dk_flagships)}</strong> 篇双内核旗舰 · <strong>{len(flagships)}</strong> 篇 OMA 精选 · <strong>{len(formalizations)}</strong> 篇实质形式化 · <strong>{len(literal_notes)}</strong> 篇字面反例/笔记</span>
        <span>Lean 4 总计：<strong>{data['total_lean_lines']:,}</strong> 行</span>
        <span>更新于 {esc(data['updated'])}</span>
        <a href="https://zenodo.org/communities/litang-academic-club/" target="_blank" rel="noopener">Zenodo 官方合集 (42)</a>
        <a href="https://github.com/h1neolzr7f/litang-academic-club/actions" target="_blank" rel="noopener">总目录 CI</a>
        <a href="https://github.com/h1neolzr7f/litang-academic-club" target="_blank" rel="noopener">GitHub 索引仓</a>
        <a href="llms.txt">llms.txt（AI 审计直读）</a>
        <a href="papers.json">papers.json</a>
        <a href="https://orcid.org/0009-0004-8721-354X" target="_blank" rel="noopener">通讯 ORCID</a>
      </div>
    </header>

    <div class="note-box">
      <strong>方法论披露与验证边界（Methodology &amp; Trust Boundary）：</strong>
      <ul>
        <li><strong>AI 辅助透明披露</strong>：本系列工作由人类选题策展与复核，结合 AI/LLM 辅助完成证明探索、Lean 4 形式化与手稿起草；<strong>所有数学正确性均不依赖任何 LLM 信用</strong>，仅以独立类型检查内核为准。</li>
        <li><strong>Tier 0 双内核纯 Mathlib 认证（5 / 5 仓 · Lean 4.34.1 + Rust <code>nanoda_bin</code>）</strong>：所有主定理均在 <code>Challenge.lean</code> 中仅 <code>import Mathlib</code> 原生陈述（零自定义 TCB 定义），单趟通过 Lean 4.34.1 默认内核与独立 Rust <code>nanoda_bin</code> 内核（经 <code>comparator</code> + <code>lean4export</code>），零 <code>sorry</code>、零 <code>native_decide</code>、仅使用标准公理 <code>&#123;propext, Classical.choice, Quot.sound&#125;</code>，完整审计报告落盘于各仓 <code>palomar_audit.json</code>。</li>
        <li><strong>Tier 1–3 公网实机内核 CI（37 / 37 仓 · Lean 4.33.1）</strong>：目标陈述 <code>OMAStatements/S_*.lean</code> 均由第三方贡献者预先冻结，全部 37 仓运行独立 GitHub Actions 内核编译、<code>#print axioms</code> 检查与零依赖 Python 复核，并附 <code>DEVIATIONS.md</code> 忠实度审计。</li>
        <li><strong>预印本状态</strong>：全部 {data['total_papers']} 篇均为 Zenodo 开放预印本与代码归档，<strong>尚未经过传统学术期刊同行评审</strong>。</li>
      </ul>
    </div>

    <div class="tier-summary">
      <div class="tier-card t0">
        <strong>Tier 0 · 双内核旗舰（{len(dk_flagships)} 篇）</strong>
        Lean 4.34.1 + Rust <code>nanoda_bin</code> 双内核认证（{dk_lines:,}L · {dk_theorems} 条纯 Mathlib 定理），覆盖量子多体 Lieb–Robinson / Hastings 聚类 / LSM &amp; AKLT 间隙与度量几何 Ball 扩张 / Lang–Plaut / ℓ₁ Cotype 2。
      </div>
      <div class="tier-card t1">
        <strong>Tier 1 · OMA 核心精选（{len(flagships)} 篇）</strong>
        8 篇 MathOverflow / OEIS 多年未解公开题的原创证明/反例 + 2 篇 3,300–5,200 行级自包含大型形式化工程，全配公网 Lean 4.33.1 内核 CI 与 <code>DEVIATIONS.md</code>。
      </div>
      <div class="tier-card t2">
        <strong>Tier 2 · 实质形式化（{len(formalizations)} 篇）</strong>
        社区已有解答或细分领域已知结论的高质量自包含 Lean 4 完整机械化实现。
      </div>
      <div class="tier-card t3">
        <strong>Tier 3 · 字面反例与技术笔记（{len(literal_notes)} 篇）</strong>
        针对基准库字面陈述偏差的反例、教材习题勘误或局部引理验证；诚实标注 <code>SCOPE CAVEAT</code>，绝不与核心成果混谈。
      </div>
    </div>

    <section id="dual-kernel">
      <h2>一、双内核认证旗舰（Tier 0 · Lean 4.34.1 + Rust <code>nanoda_bin</code> · {len(dk_flagships)} 篇）</h2>
      <p class="subtitle">本组代表俱乐部最高数学深度与验证标准：全部 {dk_theorems} 条主定理均在纯 Mathlib <code>Challenge.lean</code>（零自定义 TCB）下陈述，并同时通过 Lean 4.34.1 默认内核与独立 Rust <code>nanoda_bin</code> 内核验证（总计 {dk_lines:,} 行零 <code>sorry</code> Lean 4）。</p>
      <div class="flagship-list">
        {"".join(dk_cards)}
      </div>
    </section>

    <section id="highlights">
      <h2>二、OMA 第三方基准核心精选（Tier 1 · {len(flagships)} 篇 · 均配公网 Lean 4.33.1 内核 CI）</h2>
      <p class="subtitle">围绕 <code>lefttosolve2/open-math-agents</code> 第三方冻结声明完成的 10 篇精选成果；每篇均可展开核对冻结主定理签名，并查看 GitHub Actions 独立编译日志与 <code>DEVIATIONS.md</code>。</p>
      <div class="flagship-list">
        {"".join(flagship_cards)}
      </div>
    </section>

    <div class="verify-box" style="margin-top:26px;">
      <strong>零信任本地复核命令（Reproduce Locally）：</strong>任选一篇双内核旗舰仓（如 Batch #5 量子多体局域性与质量间隙），拉取 Mathlib 缓存即可实机零信任复核：
      <pre>git clone https://github.com/h1neolzr7f/quantum-mass-gap-locality-lean.git && cd quantum-mass-gap-locality-lean
lake exe cache get && lake build</pre>
    </div>

    <section id="archive">
      <h2>三、全部 {len(papers_sorted)} 篇完整档案（按分层与代码体量排序）</h2>
      <div class="controls">
        <div class="search-row">
          <input id="search" class="search-input" type="search" placeholder="按题号、关键词、定理名、作者或 DOI 搜索（例如 Lieb-Robinson、AKLT、Lang-Plaut、H(4,6)）…" />
          <div class="tier-toggle" role="group" aria-label="层级筛选">
            <button class="tier-btn active" data-tier="all" type="button">全部 ({len(papers)})</button>
            <button class="tier-btn" data-tier="dual_kernel_flagship" type="button">双内核旗舰 ({len(dk_flagships)})</button>
            <button class="tier-btn" data-tier="flagship" type="button">OMA 精选 ({len(flagships)})</button>
            <button class="tier-btn" data-tier="formalization" type="button">实质形式化 ({len(formalizations)})</button>
            <button class="tier-btn" data-tier="literal_note" type="button">字面反例/笔记 ({len(literal_notes)})</button>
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

      <div class="count-line" id="count-line">显示 {len(papers_sorted)} / {len(papers_sorted)} 篇预印本（按层级优先、Lean 4 体量降序）</div>
      <div class="paper-list" id="paper-list">
        {"".join(cards_html)}
      </div>
    </section>

    <section class="members">
      <h2>成员与 ORCID</h2>
      <p class="subtitle" style="margin-bottom:0">
        成员均以公开笔名与已核验 ORCID 署名；第 1–13 篇为前 7 位，第 14–21 篇加入 <code>zorda</code>，第 22–{data['total_papers']} 篇（含全部 {len(dk_flagships)} 篇双内核旗舰）为全部 9 位。
      </p>
      <div class="member-grid">
        {"".join(f'<div class="member-item"><span>{"<strong>"+esc(n)+"</strong>（通讯）" if i==0 else esc(n)}</span><a href="https://orcid.org/{o}" target="_blank" rel="noopener">{o}</a></div>' for i,(n,o,_) in enumerate(MEMBERS))}
      </div>
    </section>

    <footer>
      <span>理塘学术俱乐部（Litang Academic Club）· 预印本 CC-BY-4.0 / 代码 MIT</span>
      <span>
        <a href="https://zenodo.org/communities/litang-academic-club/" target="_blank" rel="noopener">Zenodo 合集 (42)</a> ·
        <a href="https://github.com/h1neolzr7f/litang-academic-club" target="_blank" rel="noopener">GitHub 索引仓</a> ·
        <a href="llms.txt">llms.txt</a> ·
        <a href="papers.json">papers.json</a> ·
        <a href="mailto:dinglitangking@gmail.com">联系邮箱</a>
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
        "# Litang Academic Club (理塘学术俱乐部) — Agent Audit Manifest",
        "",
        f"> Curated four-tier archive of {data['total_papers']} Lean 4 + Mathlib proofs and disproofs ({data['total_lean_lines']:,} LOC, {data['total_pages']} pages, {data['total_papers']} permanent Zenodo DOIs): {len(dk_flagships)} dual-kernel certified flagships (Lean 4.34.1 + Rust nanoda_bin) + {oma_count} live GitHub-CI verified proofs/disproofs against third-party frozen MathOverflow/OEIS statements.",
        "",
        "## Authoritative Machine-Verifiable Endpoints",
        "- Online SSR Index (no JS required): https://h1neolzr7f.github.io/litang-academic-club/",
        "- Machine-Readable JSON Catalog (with tiers, Lean signatures, scope audits): https://h1neolzr7f.github.io/litang-academic-club/papers.json",
        f"- CERN Zenodo Community ({data['total_papers']} DOIs): https://zenodo.org/communities/litang-academic-club/",
        "- Zenodo Public API (unauthenticated): https://zenodo.org/api/communities/litang-academic-club/records?size=25&page=1",
        f"- Catalog CI ({data['total_papers']}-repo DOI + SHA-256 + hygiene + replay): https://github.com/h1neolzr7f/litang-academic-club/actions",
        "- Upstream Third-Party Benchmark PRs (lefttosolve2/open-math-agents): https://github.com/lefttosolve2/open-math-agents/pulls/h1neolzr7f",
        "- Corresponding Author ORCID: https://orcid.org/0009-0004-8721-354X (litangking)",
        "",
        "## Methodology, AI Assistance & Zero-Trust Verification Boundary",
        f"- Archive breakdown: {data['total_papers']} Zenodo preprints total = {len(dk_flagships)} Tier-0 Dual-Kernel Flagships ({dk_lines:,} LOC Lean 4.34.1, {dk_theorems} pure-Mathlib theorems) + {len(flagships)} Tier-1 OMA Selected Highlights + {len(formalizations)} Tier-2 Substantial Formalizations + {len(literal_notes)} Tier-3 Literal-Statement Disproofs / Technical Notes ({oma_lines:,} LOC Lean 4.33.1).",
        "- AI Assistance Disclosure: Proof search, Lean 4 formalization, and manuscript drafting involved AI/LLM workflows under human curation and verification. Mathematical validity relies strictly on independent kernel typechecking, never on LLM assertions.",
        "- Verification Boundary (Explicit Distinction):",
        "  1. Tier 0 Dual-Kernel + Live GitHub CI Certified Flagships (6 / 6 Repositories · Lean 4.34.1 + Rust nanoda_bin + Pinned lake-manifest.json): Every headline theorem is stated in `Challenge.lean` importing ONLY `Mathlib` (0 custom definitions in the TCB), compiled with 0 `sorry` and 0 `native_decide`, standard axioms `{propext, Classical.choice, Quot.sound}` only, and independently verified by both the Lean 4.34.1 default kernel and the independent Rust `nanoda_bin` kernel via `comparator` + `lean4export` (attestations archived in each repo's `palomar_audit.json`).",
        "  2. Tier 1–3 Per-Repository Lean 4.33.1 Kernel CI (37 / 37 Repositories): Every OMA repository runs `.github/workflows/lean-verify.yml` on GitHub-hosted Ubuntu runners against third-party frozen `OMAStatements/S_*.lean`, checks `#print axioms` after an unforgeable runtime nonce, includes `DEVIATIONS.md`, and runs a zero-dependency Python verifier.",
        f"  3. Catalog-Wide Audit CI (`verify-catalog.yml`): Independently verifies Zenodo Community API liveness ({data['total_papers']}/{data['total_papers']} DOIs), Challenge/proof/statement SHA-256 integrity, zero forbidden tokens across all {data['total_papers']} repos, dual-kernel attestations ({len(dk_flagships)}/{len(dk_flagships)}), and Python replay scripts (37/37).",
        "- Publication Status: Open-access Zenodo preprints (CC-BY-4.0 text / MIT code); not yet peer-reviewed by traditional academic journals.",
        "",
        f"## Tier 0: Dual-Kernel Certified Flagships ({len(dk_flagships)} Papers — Lean 4.34.1 + Rust nanoda_bin, Pure Mathlib TCB)",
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
            f"- GitHub: {p['github_url']} | Independent Lean CI: {p['github_url']}/actions/workflows/lean_ci.yml | Palomar Audit: {p['github_url']}/blob/main/{p['palomar_audit_file']}\n"
            f"- Headline Declarations:\n```lean\n{p['statement_lean']}\n```\n"
        )

    llms += [
        f"## Tier 1: OMA Selected Highlights ({len(flagships)} Papers — Live Lean 4.33.1 Kernel CI + DEVIATIONS.md)",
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
            f"- Live Lean 4 Kernel CI: {p['lean_ci_workflow']} | DEVIATIONS.md: {p['deviations_url']}\n"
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
            f"   - DOI: https://doi.org/{p['doi']} | GitHub: {p['github_url']} | CI: {p['lean_ci_workflow']}"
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
            f"   - DOI: https://doi.org/{p['doi']} | GitHub: {p['github_url']} | CI: {p['lean_ci_workflow']}"
        )

    with open(os.path.join(DOCS, "llms.txt"), "w", encoding="utf-8") as fp:
        fp.write("\n".join(llms) + "\n")

    # 6. Build docs/sitemap.xml and docs/robots.txt
    upd = data["updated"]
    sitemap = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        f'  <url><loc>https://h1neolzr7f.github.io/litang-academic-club/</loc><lastmod>{upd}</lastmod></url>\n'
        f'  <url><loc>https://h1neolzr7f.github.io/litang-academic-club/llms.txt</loc><lastmod>{upd}</lastmod></url>\n'
        f'  <url><loc>https://h1neolzr7f.github.io/litang-academic-club/papers.json</loc><lastmod>{upd}</lastmod></url>\n'
        '</urlset>\n'
    )
    with open(os.path.join(DOCS, "sitemap.xml"), "w", encoding="utf-8") as fp:
        fp.write(sitemap)
    with open(os.path.join(DOCS, "robots.txt"), "w", encoding="utf-8") as fp:
        fp.write("User-agent: *\nAllow: /\nSitemap: https://h1neolzr7f.github.io/litang-academic-club/sitemap.xml\n")

    # 7. Rebuild README.md with curated 4-tier structure
    rm = [
        "# 理塘学术俱乐部 · Litang Academic Club",
        "",
        f"[![Verify {data['total_papers']} Repos & DOIs](https://github.com/h1neolzr7f/litang-academic-club/actions/workflows/verify-catalog.yml/badge.svg)](https://github.com/h1neolzr7f/litang-academic-club/actions/workflows/verify-catalog.yml)",
        f"[![Zenodo Community](https://img.shields.io/badge/Zenodo-Community%20({data['total_papers']})-1682d4.svg)](https://zenodo.org/communities/litang-academic-club/)",
        "[![Dual-Kernel Verified](https://img.shields.io/badge/Tier%200-Lean%204.34.1%20%2B%20Rust%20nanoda-b45309.svg)](#tier-0--双内核认证旗舰dual-kernel-flagships--5-篇)",
        "[![Online Index](https://img.shields.io/badge/Index-GitHub%20Pages-2f6f4e.svg)](https://h1neolzr7f.github.io/litang-academic-club/)",
        "[![License: CC BY 4.0](https://img.shields.io/badge/Preprints-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)",
        "[![License: MIT](https://img.shields.io/badge/Code-MIT-blue.svg)](https://opensource.org/licenses/MIT)",
        "",
        f"这里是 **理塘学术俱乐部（Litang Academic Club）** 的 Lean 4 + Mathlib 形式化数学分层索引仓库，现收录 **{data['total_papers']} 篇**零 `sorry`、零 `native_decide` 的机器验证成果（合计 **{data['total_lean_lines']:,} 行** Lean 4、**{data['total_pages']} 页**预印本、**{data['total_papers']} 枚永久 Zenodo DOI**）。",
        "",
        f"为避免将高难度原创突破、常规形式化与字面偏差反例混为一谈，本仓库严格按验证强度与数学原创性分为四个层级：**Tier 0 双内核认证旗舰（{len(dk_flagships)} 篇，Lean 4.34.1 + Rust `nanoda_bin`）**、**Tier 1 OMA 核心精选（{len(flagships)} 篇）**、**Tier 2 实质形式化（{len(formalizations)} 篇）**、**Tier 3 字面反例与技术笔记（{len(literal_notes)} 篇）**。",
        "",
        f"<sub>Curated four-tier archive of {data['total_papers']} Lean 4 + Mathlib formalizations ({data['total_lean_lines']:,} LOC, {data['total_papers']} Zenodo DOIs): {len(dk_flagships)} dual-kernel certified flagships (Lean 4.34.1 + independent Rust <code>nanoda_bin</code>, pure-Mathlib TCB) + {oma_count} live GitHub-CI verified proofs/disproofs against third-party frozen MathOverflow/OEIS statements.</sub>",
        "",
        "- **在线检索页（SSR 分层展示 + 声明展开 + BibTeX）**：[h1neolzr7f.github.io/litang-academic-club](https://h1neolzr7f.github.io/litang-academic-club/)",
        "- **AI Agent 审计直读入口**：[llms.txt](https://h1neolzr7f.github.io/litang-academic-club/llms.txt) · [papers.json](https://h1neolzr7f.github.io/litang-academic-club/papers.json)",
        f"- **Zenodo 官方合集（CERN · {data['total_papers']} 篇）**：[zenodo.org/communities/litang-academic-club](https://zenodo.org/communities/litang-academic-club/)",
        "- **第三方上游提交记录**：[lefttosolve2/open-math-agents PRs](https://github.com/lefttosolve2/open-math-agents/pulls/h1neolzr7f)（当前处于 `open` 待审队列，仅作公开时间戳溯源）",
        "- **通讯联系**：`litangking`（ORCID: [0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X) · `dinglitangking@gmail.com`）",
        "",
        "## 方法论披露与验证边界（Methodology & Trust Boundary）",
        "",
        "- **AI 辅助透明披露**：选题策展与复核由人类主导，证明探索、Lean 4 形式化与手稿起草使用了 AI/LLM 辅助流程；**数学正确性完全不依赖 LLM 信用**，仅以独立内核检验为准。",
        "- **三层公开验证边界（诚实区分）**：",
        f"  1. **Tier 0 双内核认证旗舰（{len(dk_flagships)} / {len(dk_flagships)} 仓 · Lean 4.34.1 + Rust `nanoda_bin`）**：所有主定理（共 {dk_theorems} 条）均在 `Challenge.lean` 仅 `import Mathlib` 原生陈述（零自定义 TCB 定义），单趟通过 Lean 4.34.1 默认内核与独立 Rust `nanoda_bin` 内核验证（零 `sorry`、零 `native_decide`、仅用 `{{propext, Classical.choice, Quot.sound}}`），审计报告落盘于各仓 `palomar_audit.json`。",
        f"  2. **Tier 1–3 公网实机内核 CI（{oma_count} / {oma_count} 仓 · Lean 4.33.1）**：目标陈述 `lean/OMAStatements/S_*.lean` 由第三方预先冻结，全部 {oma_count} 仓在 GitHub Actions 独立 Ubuntu 环境实机跑通 `lake env lean`、`#print axioms` 校验与零依赖 Python 复核，并附 `DEVIATIONS.md` 声明审计。",
        f"  3. **总目录跨仓审计 CI**：[`verify-catalog.yml`](.github/workflows/verify-catalog.yml) 一次性校验全部 {data['total_papers']} 枚 Zenodo DOI 在线解析、代码与声明 SHA-256、零禁用词扫描、双内核审计报告（5/5）与独立 Python 复核脚本（37/37）。",
        "- **预印本定位**：全部归档为 Zenodo 开放预印本与代码资料，**尚未经过传统学术期刊同行评审**。",
        "",
        "---",
        "",
        f"## Tier 0 · 双内核认证旗舰（Dual-Kernel Flagships · {len(dk_flagships)} 篇）",
        "",
        f"覆盖**量子多体局域性 / 质量间隙 / Haldane–LSM 二分法**与**度量几何 / 泛函分析**五大核心课题，共 **{dk_theorems} 条纯 Mathlib 主定理**、**{dk_lines:,} 行** Lean 4.34.1 代码，全部同时通过 Lean 4.34.1 与独立 Rust `nanoda_bin` 双内核认证。",
        "",
        "| 编号 | 学科 | 核心突破与主要定理 | 规模与验证 | DOI / 仓库 / 审计 |",
        "| :--- | :--- | :--- | :-: | :--- |",
    ]
    for r in dk_flagships:
        pa_url = f"{r['github_url']}/blob/main/{r['palomar_audit_file']}"
        ch_url = f"{r['github_url']}/blob/main/Challenge.lean"
        rm.append(
            f"| `{r['id']}` | {r['category_zh']} | {r['summary_zh']} | "
            f"{r['lean_lines']:,}L · {r.get('headline_theorem_count',0)} 定理 · {r['pages']}p (`{r.get('palomar_duration_sec',0)}s`) | "
            f"[DOI]({r['zenodo_url']}) · [Repo]({r['github_url']}) · [Challenge]({ch_url}) · [Audit]({pa_url}) |"
        )

    rm += [
        "",
        "```bash",
        "# 示例：本地零信任复核 Batch #5 量子多体局域性与质量间隙（5 条 100% 无条件纯 Mathlib 定理）",
        "git clone https://github.com/h1neolzr7f/quantum-mass-gap-locality-lean.git && cd quantum-mass-gap-locality-lean",
        "lake exe cache get && lake build",
        "```",
        "",
        "---",
        "",
        f"## Tier 1 · OMA 第三方基准核心精选（Selected Highlights · {len(flagships)} 篇）",
        "",
        "包含 **8 篇 MathOverflow / OEIS 多年未解公开题的原创证明或反例** 与 **2 篇 3,300–5,200 行级自包含大型形式化工程**。所有条目均可在各自仓库查看公网 Lean 4.33.1 内核编译日志与 `DEVIATIONS.md`。",
        "",
        "| 题号 | 类型 | 摘要与范围说明 | 第三方声明作者 | 规模 | Lean 4 内核 CI | DOI / 审计 |",
        "| :--- | :-: | :--- | :--- | :-: | :-: | :--- |",
    ]
    for r in flagships:
        kzh = "反例" if r["kind"] == "disproof" else "证明"
        tag = "原创" if r["novelty_category"] == "original_open_problem" else "大型形式化"
        badge = f"[![Lean 4 CI]({r['lean_ci_badge']})]({r['lean_ci_workflow']})"
        rm.append(
            f"| [`{r['id']}`]({r['source_url']}) | {tag}·{kzh} | {r['summary_zh']} | `{r['statement_author']}` | "
            f"{r['lean_lines']:,}L · {r['pages']}p | {badge} | "
            f"[DOI]({r['zenodo_url']}) · [Repo]({r['github_url']}) · [DEVIATIONS]({r['deviations_url']}) |"
        )

    rm += [
        "",
        "---",
        "",
        f"## Tier 2 · 实质形式化与社区证明机械化（Substantial Formalizations · {len(formalizations)} 篇）",
        "",
        "原题在社区已有回答、评论区已有思路或属领域已知事实，本组提供完整、自包含、无 `sorry` 的 Lean 4 机械化实现。",
        "",
        "| 题号 | 类型 | 内容简述 | 声明作者 | 规模 | Lean 4 内核 CI | Zenodo DOI / 仓库 / 审计 |",
        "| :--- | :-: | :--- | :--- | :-: | :-: | :--- |",
    ]
    for r in formalizations:
        kzh = "反例" if r["kind"] == "disproof" else "证明"
        badge = f"[![Lean 4 CI]({r['lean_ci_badge']})]({r['lean_ci_workflow']})"
        rm.append(
            f"| [`{r['id']}`]({r['source_url']}) | {kzh} | {r['summary_zh']} | `{r['statement_author']}` | "
            f"{r['lean_lines']:,}L · {r['pages']}p | {badge} | [DOI]({r['zenodo_url']}) · [Repo]({r['github_url']}) · [DEVIATIONS]({r['deviations_url']}) |"
        )

    rm += [
        "",
        "---",
        "",
        f"## Tier 3 · 字面陈述反例、教材勘误与技术笔记（Literal Disproofs & Technical Notes · {len(literal_notes)} 篇）",
        "",
        "> **诚实说明**：以下条目主要针对基准库中既有的**字面形式化陈述**（部分与原帖意图存在范围差异，均在 `papers.json` / `llms.txt` 与对应论文 Scope 章节中以 `SCOPE CAVEAT` 明确标注）、教材习题勘误或局部引理验证。归档仅作完整记录，**不作为核心数学原创成果展示**。",
        "",
        "| 题号 | 类型 | 内容与范围限定说明 | 规模 | Lean 4 内核 CI | Zenodo DOI / 仓库 / 审计 |",
        "| :--- | :-: | :--- | :-: | :-: | :--- |",
    ]
    for r in literal_notes:
        kzh = "反例" if r["kind"] == "disproof" else "证明"
        badge = f"[![Lean 4 CI]({r['lean_ci_badge']})]({r['lean_ci_workflow']})"
        rm.append(
            f"| [`{r['id']}`]({r['source_url']}) | {kzh} | {r['summary_zh']}（<sub>{r['scope_audit']}</sub>） | "
            f"{r['lean_lines']:,}L · {r['pages']}p | {badge} | [DOI]({r['zenodo_url']}) · [Repo]({r['github_url']}) · [DEVIATIONS]({r['deviations_url']}) |"
        )

    rm += [
        "",
        "## 成员与 ORCID",
        "",
        "| 署名 | ORCID | 备注 |",
        "| :--- | :--- | :--- |",
    ]
    for n, o, note in MEMBERS:
        rm.append(f"| `{n}` | [{o}](https://orcid.org/{o}) | {note} |")
    rm += [
        "",
        "## 许可与引用",
        "",
        "- 预印本 PDF 与文字说明采用 [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/) 许可；Lean 4 源码、验证脚本与本索引站代码采用 [MIT](LICENSE) 许可。",
        "- 每篇独立仓库均附有 `CITATION.cff` 与 `.zenodo.json`，也可直接在[在线索引页](https://h1neolzr7f.github.io/litang-academic-club/)复制对应 BibTeX。",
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
