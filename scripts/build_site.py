#!/usr/bin/env python3
"""Build static SSR docs/index.html (with JSON-LD), docs/llms.txt, sitemap.xml, robots.txt, and README.md."""
import html
import json
import os

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
DATA_PATH = os.path.join(ROOT, "data", "papers.json")
DOCS = os.path.join(ROOT, "docs")

CAT_ORDER = [
    ("combinatorics", "组合、图论与离散几何", "Combinatorics, Graph Theory & Discrete Geometry"),
    ("number_theory", "数论与序列理论", "Number Theory & Sequences"),
    ("algebra", "代数、群论与代数几何", "Algebra, Group Theory & Algebraic Geometry"),
    ("topology", "拓扑与微分几何", "Topology & Differential Geometry"),
    ("analysis", "分析与对称空间几何", "Analysis & Symmetric Spaces"),
    ("probability", "概率论与随机图", "Probability & Random Graphs"),
    ("order_linal", "序理论、范畴论与数值线性代数", "Order Theory, Category Theory & Numerical Linear Algebra"),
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


def build():
    data = json.load(open(DATA_PATH, encoding="utf-8"))
    papers = data["papers"]
    papers_by_lines = sorted(papers, key=lambda p: (-p["lean_lines"], p["zenodo_id"]))

    # 1. Sync docs/papers.json
    with open(os.path.join(DOCS, "papers.json"), "w", encoding="utf-8") as fp:
        json.dump(data, fp, ensure_ascii=False, indent=2)

    # 2. Build Schema.org JSON-LD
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
                    "Independent formalization group writing Lean 4 + Mathlib proofs, counterexamples, "
                    "and standalone Python verification scripts for selected problems from MathOverflow and OEIS."
                ),
            },
            {
                "@type": "ItemList",
                "name": "Litang Academic Club Lean 4 Preprint Catalog",
                "numberOfItems": len(papers_by_lines),
                "itemListElement": [
                    {
                        "@type": "ListItem",
                        "position": idx,
                        "item": {
                            "@type": "ScholarlyArticle",
                            "name": p["title"],
                            "identifier": p["doi"],
                            "sameAs": f"https://doi.org/{p['doi']}",
                            "url": p["zenodo_url"],
                            "codeRepository": p["github_url"],
                            "datePublished": p["date"],
                            "license": "https://creativecommons.org/licenses/by/4.0/",
                            "isAccessibleForFree": True,
                            "publisher": {"@type": "Organization", "name": "Zenodo"},
                            "author": [{"@type": "Person", "name": a} for a in p["authors"]],
                        },
                    }
                    for idx, p in enumerate(papers_by_lines, 1)
                ],
            },
        ],
    }

    # 3. Pre-render ALL 37 paper cards into static HTML (visible with JS OFF!)
    cards_html = []
    for p in papers_by_lines:
        is_dis = p["kind"] == "disproof"
        pr_html = (
            f'<a href="{esc(p["upstream_pr"])}" target="_blank" rel="noopener">OMA PR #{p["upstream_pr_number"]}</a>'
            if p.get("upstream_pr")
            else ""
        )
        sha_short = (p.get("lean_sha256") or "")[:12]
        sha_badge = f' · sha256:{sha_short}' if sha_short else ""
        search_hay = esc(
            f"{p['id']} {p['title']} {p['summary_zh']} {p['doi']} {p['slug']} {p['category_zh']}".lower()
        )
        cards_html.append(
            f'<article class="paper" data-id="{esc(p["id"])}" data-cat="{esc(p["category"])}" '
            f'data-kind="{esc(p["kind"])}" data-hay="{search_hay}">\n'
            f'  <div class="paper-top">\n'
            f'    <span class="pid">{esc(p["id"])}</span>\n'
            f'    <span class="tag {"tag-disproof" if is_dis else "tag-proof"}">{"反例" if is_dis else "证明"}</span>\n'
            f'    <span class="tag tag-cat">{esc(p["category_zh"])}</span>\n'
            f'    <span class="paper-stats">{p["pages"]}p · {p["lean_lines"]:,}L · {p["author_count"]} 作者{sha_badge}</span>\n'
            f'  </div>\n'
            f'  <h3 class="paper-title">{esc(p["title"])}</h3>\n'
            f'  <p class="paper-zh">{esc(p["summary_zh"])}</p>\n'
            f'  <div class="paper-links">\n'
            f'    <a href="{esc(p["zenodo_url"])}" target="_blank" rel="noopener">Zenodo {esc(p["doi"])}</a>\n'
            f'    <a href="{esc(p["pdf_url"])}" target="_blank" rel="noopener">PDF</a>\n'
            f'    <a href="{esc(p["github_url"])}" target="_blank" rel="noopener">GitHub 源码</a>\n'
            f'    {pr_html}\n'
            f'    <a href="{esc(p["source_url"])}" target="_blank" rel="noopener">原问题</a>\n'
            f'    <button class="bib-btn" type="button" data-id="{esc(p["id"])}">BibTeX</button>\n'
            f'  </div>\n'
            f'</article>'
        )

    cat_buttons = [f'<button class="cat-btn active" data-cat="all" type="button">全部学科 ({len(papers)})</button>']
    for k, zh, _ in CAT_ORDER:
        cnt = sum(1 for p in papers if p["category"] == k)
        cat_buttons.append(f'<button class="cat-btn" data-cat="{k}" type="button">{esc(zh)} ({cnt})</button>')

    index_html = f"""<!DOCTYPE html>
<html lang="zh-CN">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>理塘学术俱乐部 · Litang Academic Club — Lean 4 形式化数学笔记与预印本索引</title>
  <meta name="description" content="理塘学术俱乐部（Litang Academic Club）在 Lean 4 与 Mathlib 下整理的 {data['total_papers']} 篇形式化数学证明、反例与纯标准库 Python 复核脚本（Zenodo 永久 DOI 开源预印本，含公开 GitHub Actions 独立验证）。" />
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
    .wrap {{ max-width: 920px; margin: 0 auto; padding: 48px 24px 72px; }}
    header {{ border-bottom: 1px solid var(--border); padding-bottom: 24px; margin-bottom: 24px; }}
    h1 {{ font-family: Georgia, "Noto Serif SC", "Songti SC", "STSong", serif; font-size: 28px; font-weight: 600; margin: 0 0 6px; }}
    .subtitle {{ color: var(--muted); font-size: 14px; margin: 0 0 14px; }}
    .intro {{ margin: 0 0 12px; color: #292524; max-width: 78ch; }}
    .intro-en {{ margin: 0 0 16px; color: var(--faint); font-size: 13.5px; max-width: 82ch; }}
    .meta-bar {{ display: flex; flex-wrap: wrap; gap: 10px 18px; font-size: 13.5px; color: var(--muted); }}
    .meta-bar a {{ color: var(--accent); text-decoration: none; border-bottom: 1px solid rgba(40, 89, 67, 0.25); }}
    .meta-bar a:hover {{ border-bottom-color: var(--accent); }}
    .note-box {{
      background: var(--surface); border: 1px solid var(--border); border-left: 3px solid var(--accent);
      padding: 14px 18px; margin-bottom: 20px; font-size: 13.5px; color: var(--muted);
    }}
    .note-box strong {{ color: var(--ink); font-weight: 600; }}
    .verify-box {{
      background: var(--surface); border: 1px solid var(--border); border-radius: 4px;
      padding: 14px 18px; margin-bottom: 26px; font-size: 13.5px; color: var(--muted);
    }}
    .verify-box pre {{
      background: var(--bg); border: 1px solid var(--border); padding: 10px 12px; overflow-x: auto;
      font-size: 12.5px; line-height: 1.5; margin: 8px 0 0; color: var(--ink);
    }}
    .controls {{ display: flex; flex-direction: column; gap: 12px; margin-bottom: 18px; }}
    .search-row {{ display: flex; flex-wrap: wrap; gap: 10px; align-items: center; }}
    .search-input {{
      flex: 1 1 260px; padding: 8px 12px; border: 1px solid var(--border);
      background: var(--surface); color: var(--ink); font-size: 14px; border-radius: 4px; outline: none;
    }}
    .search-input:focus {{ border-color: var(--accent); }}
    .kind-toggle {{ display: inline-flex; border: 1px solid var(--border); border-radius: 4px; overflow: hidden; background: var(--surface); }}
    .kind-btn {{ border: 0; background: transparent; color: var(--muted); padding: 7px 12px; font-size: 13px; cursor: pointer; }}
    .kind-btn + .kind-btn {{ border-left: 1px solid var(--border); }}
    .kind-btn.active {{ background: var(--accent-soft); color: var(--accent); font-weight: 600; }}
    .cats {{ display: flex; flex-wrap: wrap; gap: 6px; }}
    .cat-btn {{
      border: 1px solid var(--border); background: var(--surface); color: var(--muted);
      padding: 4px 10px; border-radius: 3px; font-size: 12.5px; cursor: pointer;
    }}
    .cat-btn.active {{ border-color: var(--accent); background: var(--accent-soft); color: var(--accent); font-weight: 600; }}
    .count-line {{ font-size: 13px; color: var(--faint); margin-bottom: 12px; }}
    .paper-list {{ display: flex; flex-direction: column; gap: 12px; }}
    .paper {{ background: var(--surface); border: 1px solid var(--border); border-radius: 4px; padding: 16px 18px; }}
    .paper[hidden] {{ display: none; }}
    .paper-top {{ display: flex; flex-wrap: wrap; align-items: baseline; gap: 8px; margin-bottom: 4px; }}
    .pid {{ font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; font-size: 12.5px; color: var(--muted); }}
    .tag {{ font-size: 11.5px; padding: 1px 7px; border-radius: 3px; font-weight: 500; }}
    .tag-proof {{ background: var(--accent-soft); color: var(--accent); }}
    .tag-disproof {{ background: var(--disproof-soft); color: var(--disproof); }}
    .tag-cat {{ background: #f5f5f4; color: var(--muted); }}
    .paper-stats {{ margin-left: auto; font-size: 12px; color: var(--faint); font-family: ui-monospace, SFMono-Regular, Menlo, Consolas, monospace; }}
    .paper-title {{ font-family: Georgia, "Noto Serif SC", serif; font-size: 15.5px; font-weight: 600; margin: 4px 0; color: var(--ink); line-height: 1.45; }}
    .paper-zh {{ font-size: 13.5px; color: #44403c; margin: 0 0 10px; }}
    .paper-links {{ display: flex; flex-wrap: wrap; gap: 14px; align-items: center; font-size: 13px; }}
    .paper-links a {{ color: var(--accent); text-decoration: none; }}
    .paper-links a:hover {{ text-decoration: underline; }}
    .bib-btn {{ border: 1px solid var(--border); background: var(--bg); color: var(--muted); padding: 2px 8px; border-radius: 3px; font-size: 12px; cursor: pointer; }}
    .bib-btn:hover {{ border-color: var(--accent); color: var(--accent); }}
    section.members {{ margin-top: 44px; padding-top: 24px; border-top: 1px solid var(--border); }}
    h2 {{ font-family: Georgia, "Noto Serif SC", serif; font-size: 19px; font-weight: 600; margin: 0 0 10px; }}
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
      <p class="subtitle">Lean 4 形式化数学笔记与开放预印本索引（Zenodo Archive）</p>
      <p class="intro">
        我们是一群对形式化数学和计算机辅助证明感兴趣的研究者与工程爱好者。利用业余与实验时间，我们从 MathOverflow 与 OEIS 中选取部分公开或尚未形式化的问题，尝试在 Lean 4 + Mathlib 中完成无 <code>sorry</code> 的证明或反例，并附带纯 Python 标准库的独立核验脚本与文字说明，归档于 Zenodo 以供社区审阅、复现和指正。
      </p>
      <p class="intro-en">
        Independent formalization notes and machine-checked Lean 4 proofs/disproofs for selected problems from MathOverflow and OEIS, archived as open-access Zenodo preprints with standalone stdlib Python verification scripts and public GitHub Actions CI audit logs.
      </p>
      <div class="meta-bar">
        <span>当前归档：<strong>{data['total_papers']}</strong> 篇预印本（{data['proofs']} 篇证明 / {data['disproofs']} 篇反例）</span>
        <span>Lean 4 源码：<strong>{data['total_lean_lines']:,}</strong> 行 · 共 {data['total_pages']} 页</span>
        <span>更新于 {esc(data['updated'])}</span>
        <a href="https://zenodo.org/communities/litang-academic-club/" target="_blank" rel="noopener">Zenodo 官方合集</a>
        <a href="https://github.com/h1neolzr7f/litang-academic-club/actions" target="_blank" rel="noopener">GitHub Actions 公开复核日志</a>
        <a href="https://github.com/h1neolzr7f/litang-academic-club" target="_blank" rel="noopener">GitHub 索引仓</a>
        <a href="llms.txt">llms.txt（AI/机器可读）</a>
        <a href="https://orcid.org/0009-0004-8721-354X" target="_blank" rel="noopener">通讯 ORCID</a>
      </div>
    </header>

    <div class="note-box">
      <strong>范围与说明：</strong>本页所列均为公开发布在 Zenodo 的预印本与代码归档，<strong>尚未经过传统学术期刊的同行评审</strong>。所有 Lean 4 文件均避免 <code>sorry</code>、<code>admit</code>、自定义 <code>axiom</code> 与 <code>native_decide</code>，仅依赖标准公理；部分反例针对社区既有的字面形式化陈述，与原帖语境的细微差异均已在对应论文的 Scope 章节如实说明。
    </div>

    <div class="verify-box">
      <strong>零信任独立复核（Verify Independently）：</strong>无需轻信文字叙述——任何读者或外部 AI Agent 均可直接查询 DataCite/Zenodo 公开 API、查看第三方公开的 <a href="https://github.com/h1neolzr7f/litang-academic-club/actions" target="_blank" rel="noopener">GitHub Actions 37 仓自动化复核日志</a> 与 <a href="https://github.com/lefttosolve2/open-math-agents/pulls/h1neolzr7f" target="_blank" rel="noopener">上游公开 PR 记录</a>，或在本地运行任一仓库自带的零依赖验证脚本：
      <pre>git clone https://github.com/h1neolzr7f/hamming-h46-metric-dimension.git && cd hamming-h46-metric-dimension
python3 scripts/01_verify_independent.py
curl -s https://zenodo.org/api/communities/litang-academic-club/records | head -c 400</pre>
    </div>

    <div class="controls">
      <div class="search-row">
        <input id="search" class="search-input" type="search" placeholder="按题号、关键词、标题或 DOI 搜索（例如 H(4,6)、zeta、mo-474314）…" />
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

    <div class="count-line" id="count-line">显示 {len(papers_by_lines)} / {len(papers_by_lines)} 篇预印本（按 Lean 4 代码体量降序）</div>
    <div class="paper-list" id="paper-list">
      {"".join(cards_html)}
    </div>

    <section class="members">
      <h2>成员与 ORCID</h2>
      <p class="subtitle" style="margin-bottom:0">
        成员均以公开笔名与已核验 ORCID 署名；第 1–13 篇为前 7 位，第 14–21 篇加入 <code>zorda</code>，第 22–37 篇为全部 9 位。
      </p>
      <div class="member-grid">
        {"".join(f'<div class="member-item"><span>{"<strong>"+esc(n)+"</strong>（通讯）" if i==0 else esc(n)}</span><a href="https://orcid.org/{o}" target="_blank" rel="noopener">{o}</a></div>' for i,(n,o,_) in enumerate(MEMBERS))}
      </div>
    </section>

    <footer>
      <span>理塘学术俱乐部（Litang Academic Club）· 预印本 CC-BY-4.0 / 代码 MIT</span>
      <span>
        <a href="https://zenodo.org/communities/litang-academic-club/" target="_blank" rel="noopener">Zenodo 合集</a> ·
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
    const PAPERS = {json.dumps({p["id"]: p for p in papers_by_lines}, ensure_ascii=False)};
    let state = {{ cat: "all", kind: "all", q: "" }};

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
        const okCat = state.cat === "all" || el.dataset.cat === state.cat;
        const okKind = state.kind === "all" || el.dataset.kind === state.kind;
        const okQ = !q || (el.dataset.hay || "").includes(q);
        const show = okCat && okKind && okQ;
        el.hidden = !show;
        if (show) visible++;
      }});
      document.getElementById("count-line").textContent = `显示 ${{visible}} / {len(papers_by_lines)} 篇预印本（按 Lean 4 代码体量降序）`;
    }}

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

    # 4. Build docs/llms.txt (AI-agent / non-JS crawler friendly concise verification manifest)
    llms = [
        "# Litang Academic Club (理塘学术俱乐部)",
        "",
        "> Independent formalization group archiving Lean 4 + Mathlib proofs, counterexamples, and standalone stdlib Python verification scripts for selected problems from MathOverflow and OEIS.",
        "",
        "## Authoritative Machine-Verifiable Endpoints",
        "- Online HTML Index (SSR, no JS required): https://h1neolzr7f.github.io/litang-academic-club/",
        "- Machine-Readable JSON Catalog: https://h1neolzr7f.github.io/litang-academic-club/papers.json",
        "- CERN Zenodo Community (37 published DOIs): https://zenodo.org/communities/litang-academic-club/",
        "- Zenodo Public API (unauthenticated): https://zenodo.org/api/communities/litang-academic-club/records?size=25&page=1",
        "- Public GitHub Index & CI Verification Logs: https://github.com/h1neolzr7f/litang-academic-club/actions",
        "- Upstream Independent Benchmark PRs (lefttosolve2/open-math-agents): https://github.com/lefttosolve2/open-math-agents/pulls/h1neolzr7f",
        "- Corresponding Author ORCID: https://orcid.org/0009-0004-8721-354X (litangking)",
        "",
        "## Scope & Zero-Trust Verification Notes",
        f"- Total archived preprints: {data['total_papers']} ({data['proofs']} proofs, {data['disproofs']} disproofs; {data['total_lean_lines']:,} lines of Lean 4, {data['total_pages']} A4 pages).",
        "- Status: Open-access Zenodo preprints (CC-BY-4.0 text / MIT code); not yet peer-reviewed by traditional academic journals.",
        "- Lean 4 hygiene: Zero `sorry`, `admit`, custom `axiom`, `native_decide`, `unsafe`, or `extern`; standard Lean 4 axioms only (`propext`, `Classical.choice`, `Quot.sound`).",
        "- Independent verification: Every repository includes a zero-dependency Python 3 stdlib verification script (`scripts/01_verify_artifact.py` or `scripts/01_verify_independent.py`), automatically re-executed on GitHub-hosted Ubuntu runners in `.github/workflows/verify-catalog.yml`.",
        "- Disproof scope honesty: Counterexamples (`OMA.disproof`) refute the literal formalized statement; any difference between the literal formalization and the original forum thread is explicitly documented in each paper's Scope/Remark section.",
        "",
        "## Complete 37-Preprint Catalog (Sorted by Lean 4 Size)",
    ]
    for idx, p in enumerate(papers_by_lines, 1):
        pr_str = f" | Upstream PR: {p['upstream_pr']}" if p.get("upstream_pr") else ""
        llms.append(
            f"{idx}. [{p['id']}] ({p['kind']}, {p['lean_lines']}L Lean, {p['pages']}p) {p['title']}\n"
            f"   - DOI: https://doi.org/{p['doi']} | Zenodo: {p['zenodo_url']}\n"
            f"   - GitHub: {p['github_url']}{pr_str}\n"
            f"   - Lean SHA-256: {p.get('lean_sha256', '')}"
        )
    with open(os.path.join(DOCS, "llms.txt"), "w", encoding="utf-8") as fp:
        fp.write("\n".join(llms) + "\n")

    # 5. Build docs/sitemap.xml and docs/robots.txt
    sitemap = (
        '<?xml version="1.0" encoding="UTF-8"?>\n'
        '<urlset xmlns="http://www.sitemaps.org/schemas/sitemap/0.9">\n'
        '  <url><loc>https://h1neolzr7f.github.io/litang-academic-club/</loc><lastmod>2026-12-03</lastmod></url>\n'
        '  <url><loc>https://h1neolzr7f.github.io/litang-academic-club/llms.txt</loc><lastmod>2026-12-03</lastmod></url>\n'
        '  <url><loc>https://h1neolzr7f.github.io/litang-academic-club/papers.json</loc><lastmod>2026-12-03</lastmod></url>\n'
        '</urlset>\n'
    )
    with open(os.path.join(DOCS, "sitemap.xml"), "w", encoding="utf-8") as fp:
        fp.write(sitemap)
    with open(os.path.join(DOCS, "robots.txt"), "w", encoding="utf-8") as fp:
        fp.write("User-agent: *\nAllow: /\nSitemap: https://h1neolzr7f.github.io/litang-academic-club/sitemap.xml\n")

    # 6. Update README.md with CI badge, upstream PR links, and zero-trust verification section
    rm = [
        "# 理塘学术俱乐部 · Litang Academic Club",
        "",
        "[![Verify 37 Repos & DOIs](https://github.com/h1neolzr7f/litang-academic-club/actions/workflows/verify-catalog.yml/badge.svg)](https://github.com/h1neolzr7f/litang-academic-club/actions/workflows/verify-catalog.yml)",
        "[![Zenodo Community](https://img.shields.io/badge/Zenodo-Community%20(37)-1682d4.svg)](https://zenodo.org/communities/litang-academic-club/)",
        "[![Online Index](https://img.shields.io/badge/Index-GitHub%20Pages-2f6f4e.svg)](https://h1neolzr7f.github.io/litang-academic-club/)",
        "[![License: CC BY 4.0](https://img.shields.io/badge/Preprints-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)",
        "[![License: MIT](https://img.shields.io/badge/Code-MIT-blue.svg)](https://opensource.org/licenses/MIT)",
        "",
        "这里是 **理塘学术俱乐部（Litang Academic Club）** 的形式化数学笔记与预印本索引仓库。",
        "",
        "我们是一群对形式化数学与计算机辅助证明感兴趣的爱好者和工程开发者，利用业余与实验时间，选取 MathOverflow 与 OEIS 中一些公开或尚未形式化的问题，尝试在 **Lean 4 + Mathlib** 中完成可机械检验的证明或反例，并尽量为每篇工作附上纯 Python 标准库的独立复核脚本与文字说明，归档于 [Zenodo](https://zenodo.org/communities/litang-academic-club/) 方便社区查阅、复现和指正。",
        "",
        "<sub>A small independent group writing Lean 4 formalization notes and companion verification scripts for selected problems from MathOverflow and OEIS, archived as open-access Zenodo preprints with public GitHub Actions CI verification.</sub>",
        "",
        "- **在线检索页（SSR 静态预渲染 + BibTeX + `llms.txt`）**：[h1neolzr7f.github.io/litang-academic-club](https://h1neolzr7f.github.io/litang-academic-club/)（AI/脚本直读：[llms.txt](https://h1neolzr7f.github.io/litang-academic-club/llms.txt) · [papers.json](https://h1neolzr7f.github.io/litang-academic-club/papers.json)）",
        "- **Zenodo 官方合集主页（CERN）**：[zenodo.org/communities/litang-academic-club](https://zenodo.org/communities/litang-academic-club/)",
        "- **第三方公开上游提交记录**：[lefttosolve2/open-math-agents PRs](https://github.com/lefttosolve2/open-math-agents/pulls/h1neolzr7f)（全部 37 篇均有公开对应 PR）",
        f"- **当前归档**：{data['total_papers']} 篇 Zenodo 预印本（{data['proofs']} 篇正面证明、{data['disproofs']} 篇反例，共 {data['total_lean_lines']:,} 行 Lean 4 代码、{data['total_pages']} 页 PDF）",
        "- **通讯联系**：`litangking`（ORCID: [0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X) · `dinglitangking@gmail.com`）",
        "",
        "## 独立复核方式（Zero-Trust Verification）",
        "",
        "本仓库配置了公开的 [GitHub Actions 自动化验证流水线](https://github.com/h1neolzr7f/litang-academic-club/actions/workflows/verify-catalog.yml)，由 GitHub 托管的独立 Ubuntu 环境自动完成三项公开检查：",
        "1. **全球 DOI 解析核验**：逐一验证 37 枚 DOI 在 CERN Zenodo / DataCite 的可解析状态；",
        "2. **Lean 4 纯净度与哈希校验**：重新拉取全部 37 个公开仓库，核对 `lean/*.lean` 的 SHA-256 指纹并扫描确认零 `sorry` / `admit` / 自定义 `axiom` / `native_decide`；",
        "3. **独立第二轨复核**：在干净环境中执行全部 37 个仓库自带的零第三方依赖 Python 验证脚本。",
        "",
        "```bash",
        "# 示例：本地零依赖复核 H(4,6) 度量维数 = 10（约 0.2 秒）",
        "git clone https://github.com/h1neolzr7f/hamming-h46-metric-dimension.git && cd hamming-h46-metric-dimension",
        "python3 scripts/01_verify_independent.py",
        "```",
        "",
        "## 范围与说明（Scope & Notes）",
        "",
        "- **性质定位**：本索引所列均是公开发布在 Zenodo 的预印本与形式化代码归档，**尚未经过传统学术期刊的同行评审**，定位为开放笔记与可复现材料，欢迎同行批评指正。",
        "- **检验边界**：所有 Lean 4 文件均避免 `sorry`、`admit`、自定义 `axiom` 与 `native_decide`，仅依赖 Lean 4 标准基础公理（`propext`、`Classical.choice`、`Quot.sound`）。",
        "- **反例语境说明**：部分反例（标注 `反例` / `OMA.disproof`）针对的是社区既有的字面形式化陈述；若字面形式化与原帖语境存在细微差别，我们都在对应论文的 Scope / Remark 章节中如实标明。",
        "",
        "## 预印本索引（按学科分类）",
        "",
    ]
    for cat_key, cat_zh, cat_en in CAT_ORDER:
        group = sorted([r for r in papers if r["category"] == cat_key], key=lambda r: -r["lean_lines"])
        rm.append(f"### {cat_zh}（{len(group)} 篇）")
        rm.append(f"<sub>{cat_en}</sub>")
        rm.append("")
        rm.append("| 题号 | 类型 | 内容简述 | 规模 | Zenodo DOI | 仓库 / 上游 PR |")
        rm.append("| :--- | :-: | :--- | :-: | :--- | :--- |")
        for r in group:
            kzh = "反例" if r["kind"] == "disproof" else "证明"
            pr_part = f" · [PR #{r['upstream_pr_number']}]({r['upstream_pr']})" if r.get("upstream_pr") else ""
            rm.append(
                f"| [`{r['id']}`]({r['source_url']}) | {kzh} | {r['summary_zh']} | {r['pages']}p · {r['lean_lines']:,}L | "
                f"[{r['doi']}]({r['zenodo_url']}) | [{r['slug']}]({r['github_url']}){pr_part} |"
            )
        rm.append("")

    rm += [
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

    print(f"Built SSR docs/index.html, llms.txt, sitemap.xml, robots.txt, and README.md for {len(papers)} papers.")


if __name__ == "__main__":
    build()
