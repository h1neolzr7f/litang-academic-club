# 理塘学术俱乐部 · Litang Academic Club

[![Verify 37 Repos & DOIs](https://github.com/h1neolzr7f/litang-academic-club/actions/workflows/verify-catalog.yml/badge.svg)](https://github.com/h1neolzr7f/litang-academic-club/actions/workflows/verify-catalog.yml)
[![Zenodo Community](https://img.shields.io/badge/Zenodo-Community%20(37)-1682d4.svg)](https://zenodo.org/communities/litang-academic-club/)
[![Online Index](https://img.shields.io/badge/Index-GitHub%20Pages-2f6f4e.svg)](https://h1neolzr7f.github.io/litang-academic-club/)
[![License: CC BY 4.0](https://img.shields.io/badge/Preprints-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)
[![License: MIT](https://img.shields.io/badge/Code-MIT-blue.svg)](https://opensource.org/licenses/MIT)

这里是 **理塘学术俱乐部（Litang Academic Club）** 的 Lean 4.33.1 + Mathlib 形式化数学分层索引仓库。

所有 37 篇条目的目标定理陈述均取自第三方公开基准库 [`lefttosolve2/open-math-agents`](https://github.com/lefttosolve2/open-math-agents) 中由外部贡献者事先冻结的 MathOverflow / OEIS 声明。为避免将核心未解问题与常规笔记或字面偏差反例混为一谈，本仓库严格分为三个层级：**Tier 1 核心精选（10 篇，均配公网实机 Lean 4 内核编译 CI 与 `DEVIATIONS.md`）**、**Tier 2 实质形式化（14 篇）**、**Tier 3 字面反例与技术笔记（13 篇）**。

<sub>Curated three-tier archive of Lean 4.33.1 + Mathlib proofs/disproofs against third-party frozen problem statements from MathOverflow and OEIS. All 10 Tier-1 highlights run live GitHub-hosted Lean 4 kernel compilation & axiom audits alongside explicit <code>DEVIATIONS.md</code> statement fidelity audits.</sub>

- **在线检索页（SSR 分层展示 + 冻结 Lean 声明展开 + BibTeX）**：[h1neolzr7f.github.io/litang-academic-club](https://h1neolzr7f.github.io/litang-academic-club/)
- **AI Agent 审计直读入口**：[llms.txt](https://h1neolzr7f.github.io/litang-academic-club/llms.txt) · [papers.json](https://h1neolzr7f.github.io/litang-academic-club/papers.json)
- **Zenodo 官方合集（CERN）**：[zenodo.org/communities/litang-academic-club](https://zenodo.org/communities/litang-academic-club/)
- **第三方上游提交记录**：[lefttosolve2/open-math-agents PRs](https://github.com/lefttosolve2/open-math-agents/pulls/h1neolzr7f)
- **通讯联系**：`litangking`（ORCID: [0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X) · `dinglitangking@gmail.com`）

## 方法论披露与验证边界（Methodology & Trust Boundary）

- **AI 辅助透明披露**：选题策展与复核由人类主导，证明探索、Lean 4 形式化与手稿起草使用了 AI/LLM 辅助流程；**数学正确性完全不依赖 LLM 信用**，仅以 Lean 4 内核及独立复核脚本为准。
- **第三方冻结目标（防自出题自答）**：每篇的目标陈述 `lean/OMAStatements/S_*.lean` 均由独立第三方（`@joce`、`@saphitv`、`@AndrewG179`、`@huddster2000`、`@strickvl`、`@rantech-za`、`@hulkholden`、`Sudharsan Rajendiran` 等）预先冻结。
- **两级公开 CI 验证边界（诚实区分）**：
  1. **Tier 1（10 篇核心精选）— 公网实机 Lean 4.33.1 内核 CI**：每个旗舰仓库均配置独立的 `.github/workflows/lean-verify.yml`，在 GitHub 托管的 Ubuntu 环境中拉取 Mathlib（`0df444a3`）预编译缓存、构建冻结声明模块、调用 `lake env lean` 校验完整证明与类型精确匹配、解析 `#print axioms` 确认仅用 `{propext, Classical.choice, Quot.sound}`，并运行零依赖 Python 复核脚本；同时附带 `DEVIATIONS.md` 声明忠实度审计。
  2. **全部 37 仓（总目录 CI）**：[`verify-catalog.yml`](.github/workflows/verify-catalog.yml) 验证 37 枚 Zenodo DOI 在线解析、Lean 源码 SHA-256 与零禁用词（`sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`extern`）、旗舰仓 CI/审计文件存在性，以及全部 37 个独立 Python 复核脚本。
- **预印本定位**：全部归档为 Zenodo 开放预印本与代码资料，**尚未经过传统学术期刊同行评审**。

---

## Tier 1 · 核心精选（Selected Highlights · 10 篇）

包含 **8 篇 MathOverflow / OEIS 多年未解公开题的原创证明或反例** 与 **2 篇 3,300–5,200 行级自包含大型形式化工程**。所有条目均可在各自仓库查看公网 Lean 4 内核编译日志与 `DEVIATIONS.md`。

| 题号 | 类型 | 摘要与范围说明 | 第三方声明作者 | 规模 | Lean 4 内核 CI | DOI / 审计 |
| :--- | :-: | :--- | :--- | :-: | :-: | :--- |
| [`mo-514640`](https://mathoverflow.net/questions/514640) | 原创·证明 | 确定四维六进制汉明图 H(4,6) 的精确度量维数为 10（显式 10 词分辨集 + 275 轮廓下界） | `@joce` | 3,720L · 9p | [![Lean 4 CI](https://github.com/h1neolzr7f/hamming-h46-metric-dimension/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/hamming-h46-metric-dimension/actions/workflows/lean-verify.yml) | [DOI](https://zenodo.org/records/24770116) · [Repo](https://github.com/h1neolzr7f/hamming-h46-metric-dimension) · [DEVIATIONS](https://github.com/h1neolzr7f/hamming-h46-metric-dimension/blob/main/DEVIATIONS.md) |
| [`mo-474314`](https://mathoverflow.net/questions/474314) | 原创·反例 | 构造 48 顶点、177 边、最小度 7 且色数为 6 的直线 1-平面图，否定 5-可着色猜想 | `@saphitv` | 1,422L · 9p | [![Lean 4 CI](https://github.com/h1neolzr7f/five-colorable-1-planar-graphs/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/five-colorable-1-planar-graphs/actions/workflows/lean-verify.yml) | [DOI](https://zenodo.org/records/24770135) · [Repo](https://github.com/h1neolzr7f/five-colorable-1-planar-graphs) · [DEVIATIONS](https://github.com/h1neolzr7f/five-colorable-1-planar-graphs/blob/main/DEVIATIONS.md) |
| [`mo-497814`](https://mathoverflow.net/questions/497814) | 原创·证明 | 基于 Bullett–Macdonald 恒等式证明模 2 Steenrod 代数保长 Adem 展开的尾指标下界 j_k ≥ i_k | `lefttosolve2/open-math-agents benchmark` | 1,807L · 9p | [![Lean 4 CI](https://github.com/h1neolzr7f/steenrod-adem-tail-index/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/steenrod-adem-tail-index/actions/workflows/lean-verify.yml) | [DOI](https://zenodo.org/records/24770151) · [Repo](https://github.com/h1neolzr7f/steenrod-adem-tail-index) · [DEVIATIONS](https://github.com/h1neolzr7f/steenrod-adem-tail-index/blob/main/DEVIATIONS.md) |
| [`mo-499500`](https://mathoverflow.net/questions/499500) | 原创·反例 | 借助自由代数短词典序与单卵石双模拟，证明含幺环中迫使交换性的单变量一阶语句无最大元 | `@AndrewG179` | 549L · 11p | [![Lean 4 CI](https://github.com/h1neolzr7f/ring-commutativity-one-variable-sentence/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/ring-commutativity-one-variable-sentence/actions/workflows/lean-verify.yml) | [DOI](https://zenodo.org/records/24772986) · [Repo](https://github.com/h1neolzr7f/ring-commutativity-one-variable-sentence) · [DEVIATIONS](https://github.com/h1neolzr7f/ring-commutativity-one-variable-sentence/blob/main/DEVIATIONS.md) |
| [`mo-156682`](https://mathoverflow.net/questions/156682) | 原创·证明 | 从零证明 SL₅(𝔽₁₇) 单性并在其中实现 8 阶循环子群的非对称 7-共轭类融合模式 | `@huddster2000` | 706L · 11p | [![Lean 4 CI](https://github.com/h1neolzr7f/cyclic-order8-fusion-pattern/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/cyclic-order8-fusion-pattern/actions/workflows/lean-verify.yml) | [DOI](https://zenodo.org/records/24772427) · [Repo](https://github.com/h1neolzr7f/cyclic-order8-fusion-pattern) · [DEVIATIONS](https://github.com/h1neolzr7f/cyclic-order8-fusion-pattern/blob/main/DEVIATIONS.md) |
| [`mo-110769`](https://mathoverflow.net/questions/110769) | 原创·证明 | 建立排列型一致性哈希（平衡桶排列）的五条负载偏差与有限桶障碍定理 | `@strickvl` | 2,843L · 11p | [![Lean 4 CI](https://github.com/h1neolzr7f/balanced-bucket-permutations/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/balanced-bucket-permutations/actions/workflows/lean-verify.yml) | [DOI](https://zenodo.org/records/24770129) · [Repo](https://github.com/h1neolzr7f/balanced-bucket-permutations) · [DEVIATIONS](https://github.com/h1neolzr7f/balanced-bucket-permutations/blob/main/DEVIATIONS.md) |
| [`oeis-a205532`](https://oeis.org/A205532) | 原创·证明 | 利用有限域 Frobenius 塌缩与二次剩余，证明 Hasler 关于 OEIS A205532 与 A102295 的移位猜想 | `@rantech-za` | 1,212L · 11p | [![Lean 4 CI](https://github.com/h1neolzr7f/oeis-a205532-prime-records/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/oeis-a205532-prime-records/actions/workflows/lean-verify.yml) | [DOI](https://zenodo.org/records/24771318) · [Repo](https://github.com/h1neolzr7f/oeis-a205532-prime-records) · [DEVIATIONS](https://github.com/h1neolzr7f/oeis-a205532-prime-records/blob/main/DEVIATIONS.md) |
| [`oeis-a172470`](https://oeis.org/A172470) | 原创·证明 | 结合复 Lambert W 虚部阶梯界与 1/ln 2 的 Farey 逼近，证明 A172468 的相邻差值仅取 {9, 52, 61} | `@hulkholden` | 833L · 11p | [![Lean 4 CI](https://github.com/h1neolzr7f/oeis-a172470-three-gaps/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/oeis-a172470-three-gaps/actions/workflows/lean-verify.yml) | [DOI](https://zenodo.org/records/24772525) · [Repo](https://github.com/h1neolzr7f/oeis-a172470-three-gaps) · [DEVIATIONS](https://github.com/h1neolzr7f/oeis-a172470-three-gaps/blob/main/DEVIATIONS.md) |
| [`mo-375886`](https://mathoverflow.net/questions/375886) | 大型形式化·证明 | 证明 1/ζ(s) 在 s₀ = 1/3 + 14i 处 Aitken 型有限差分序列收敛到首个非平凡零点且实部为 1/2 | `Sudharsan Rajendiran` | 5,234L · 11p | [![Lean 4 CI](https://github.com/h1neolzr7f/riemann-zeta-aitken-limit/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/riemann-zeta-aitken-limit/actions/workflows/lean-verify.yml) | [DOI](https://zenodo.org/records/24770165) · [Repo](https://github.com/h1neolzr7f/riemann-zeta-aitken-limit) · [DEVIATIONS](https://github.com/h1neolzr7f/riemann-zeta-aitken-limit/blob/main/DEVIATIONS.md) |
| [`oeis-a035319`](https://oeis.org/A035319) | 大型形式化·证明 | 以迭代 Chapuy 3-轮换双射给出亏格 n 单顶点单面有向地图计数公式 (4n-1)!!/(2n+1) 的纯组合证明 | `lefttosolve2/open-math-agents benchmark` | 3,344L · 11p | [![Lean 4 CI](https://github.com/h1neolzr7f/one-face-orientable-maps-harer-zagier/actions/workflows/lean-verify.yml/badge.svg)](https://github.com/h1neolzr7f/one-face-orientable-maps-harer-zagier/actions/workflows/lean-verify.yml) | [DOI](https://zenodo.org/records/24771374) · [Repo](https://github.com/h1neolzr7f/one-face-orientable-maps-harer-zagier) · [DEVIATIONS](https://github.com/h1neolzr7f/one-face-orientable-maps-harer-zagier/blob/main/DEVIATIONS.md) |

```bash
# 示例：在本地零信任复核 H(4,6) 度量维数 = 10（Lean 4.33.1 内核 + 0.2s Python 独立重放）
git clone https://github.com/h1neolzr7f/hamming-h46-metric-dimension.git && cd hamming-h46-metric-dimension
(cd lean && lake exe cache get && lake build OMAStatements.S_mo_514640 && lake env lean mo-514640.lean)
python3 scripts/01_verify_independent.py
```

---

## Tier 2 · 实质形式化与社区证明机械化（Substantial Formalizations · 14 篇）

原题在社区已有回答、评论区已有思路或属领域已知事实，本组提供完整、自包含、无 `sorry` 的 Lean 4 机械化实现。

| 题号 | 类型 | 内容简述 | 声明作者 | 规模 | Zenodo DOI / 仓库 |
| :--- | :-: | :--- | :--- | :-: | :--- |
| [`mo-430056`](https://mathoverflow.net/questions/430056) | 证明 | 以 Šura-Bura 分离、砖墙回路与缠绕数初等证明 2-球面开圆盘并补集的 Jordan 曲线分离准则 | `Sudharsan Rajendiran` | 2,042L · 10p | [10.5281/zenodo.24770666](https://zenodo.org/records/24770666) · [sphere-disk-complement-jordan](https://github.com/h1neolzr7f/sphere-disk-complement-jordan) |
| [`mo-297137`](https://mathoverflow.net/questions/297137) | 证明 | 证明平面 n 点集最小角的最大值为 π/n，且等号仅在正 n 边形取到 | `@max-otc` | 1,621L · 9p | [10.5281/zenodo.24770708](https://zenodo.org/records/24770708) · [planar-point-sets-minimum-angle](https://github.com/h1neolzr7f/planar-point-sets-minimum-angle) |
| [`mo-339700`](https://mathoverflow.net/questions/339700) | 证明 | 借初等素滤子 Priestley 对偶构造 ω 上 2^{ℵ₀} 个两两不同构但任意闭区间均与自身同构的分配格 | `Sudharsan Rajendiran` | 1,532L · 11p | [10.5281/zenodo.24771352](https://zenodo.org/records/24771352) · [interval-isomorphic-countable-lattices](https://github.com/h1neolzr7f/interval-isomorphic-countable-lattices) |
| [`mo-467022`](https://mathoverflow.net/questions/467022) | 证明 | 经 Householder 锥与大圆切片证明球面均匀测度下多元多项式与维数无关的反集中常数 1/(10 max(d,1)) | `Sudharsan Rajendiran` | 1,200L · 10p | [10.5281/zenodo.24770660](https://zenodo.org/records/24770660) · [sphere-polynomial-anticoncentration](https://github.com/h1neolzr7f/sphere-polynomial-anticoncentration) |
| [`mo-173212`](https://mathoverflow.net/questions/173212) | 证明 | 以受控配对测度与一致偏差界证明交替循环多重积分在 (a,b)→(0,-1) 时的二维联合渐近极限 | `Sudharsan Rajendiran` | 1,109L · 11p | [10.5281/zenodo.24771324](https://zenodo.org/records/24771324) · [circular-multiple-integral-asymptotics](https://github.com/h1neolzr7f/circular-multiple-integral-asymptotics) |
| [`mo-131310`](https://mathoverflow.net/questions/131310) | 证明 | 以 BondAlgebra 与 Chernoff 界非渐近刻画 Erdős–Rényi 随机图中两固定顶点的局部边连通度 | `@strickvl` | 1,107L · 10p | [10.5281/zenodo.24770554](https://zenodo.org/records/24770554) · [random-graph-local-edge-connectivity](https://github.com/h1neolzr7f/random-graph-local-edge-connectivity) |
| [`mo-443843`](https://mathoverflow.net/questions/443843) | 反例 | 在 sl₂(ℂ)×sl₂(ℂ) 中构造 3 维极大幂幺子代数模，否定限制表示直和项猜想 | `@Aryan-Poonacha` | 996L · 11p | [10.5281/zenodo.24771425](https://zenodo.org/records/24771425) · [unipotent-restriction-direct-summands](https://github.com/h1neolzr7f/unipotent-restriction-direct-summands) |
| [`mo-423475`](https://mathoverflow.net/questions/423475) | 证明 | 绕开 Sard 定理，以定量鸽巢避碰与光滑隆起覆盖证明任意正维无边流形存在到 ℝ² 的微分非零映射 | `Sudharsan Rajendiran` | 740L · 11p | [10.5281/zenodo.24772477](https://zenodo.org/records/24772477) · [manifold-nonvanishing-differential-r2](https://github.com/h1neolzr7f/manifold-nonvanishing-differential-r2) |
| [`mo-433260`](https://mathoverflow.net/questions/433260) | 证明 | 在 9 阶 Hall 平移平面中构造固定同一 13 点 Baer 子平面的两个不同 Baer 对合 | `@Aryan-Poonacha` | 664L · 11p | [10.5281/zenodo.24772468](https://zenodo.org/records/24772468) · [baer-involutions-same-plane](https://github.com/h1neolzr7f/baer-involutions-same-plane) |
| [`mo-281713`](https://mathoverflow.net/questions/281713) | 证明 | 证明截断与无穷矩阵 Neumann 级数最佳 Loewner 比较因子的精确下确界可达性与双边乘性界 | `@marcusbuffett` | 390L · 11p | [10.5281/zenodo.24773003](https://zenodo.org/records/24773003) · [matrix-neumann-partial-sum-loewner](https://github.com/h1neolzr7f/matrix-neumann-partial-sum-loewner) |
| [`mo-447546`](https://mathoverflow.net/questions/447546) | 反例 | 在 [0,1]→ℝ 上以 f(t)=t(sin²(1/t)+t) 给出单点可缩纤维下局部纤维弱同伦等价的反例 | `@AndrewG179` | 378L · 11p | [10.5281/zenodo.24772992](https://zenodo.org/records/24772992) · [locally-weakly-contractible-disproof](https://github.com/h1neolzr7f/locally-weakly-contractible-disproof) |
| [`mo-143065`](https://mathoverflow.net/questions/143065) | 证明 | 在 ℤ[(1+√-11)/2] 中证明对 (-3+4ω, -5+2ω) 最优欧几里得除法为 5 步，而任意最小余数链恒为 6 步 | `formalized by @fabiengrilleau` | 361L · 10p | [10.5281/zenodo.24773040](https://zenodo.org/records/24773040) · [euclidean-algorithm-minimal-remainder-nonoptimal](https://github.com/h1neolzr7f/euclidean-algorithm-minimal-remainder-nonoptimal) |
| [`mo-415983`](https://mathoverflow.net/questions/415983) | 证明 | 证明超立方体 [0,1]^n 的 m 维对角截面至多有 2 + C(n,m)(2^m - 2) 个顶点 | `lefttosolve2/open-math-agents benchmark` | 325L · 11p | [10.5281/zenodo.24772868](https://zenodo.org/records/24772868) · [hypercube-diagonal-section-vertices](https://github.com/h1neolzr7f/hypercube-diagonal-section-vertices) |
| [`mo-484164`](https://mathoverflow.net/questions/484164) | 证明 | 刻画二元 Laurent 多项式环极大理想在全环面与单元素缩放下的轨道传递性与非有限性 | `lefttosolve2/open-math-agents benchmark` | 250L · 11p | [10.5281/zenodo.24773607](https://zenodo.org/records/24773607) · [laurent-torus-orbit-finiteness](https://github.com/h1neolzr7f/laurent-torus-orbit-finiteness) |

---

## Tier 3 · 字面陈述反例、教材勘误与技术笔记（Literal Disproofs & Technical Notes · 13 篇）

> **诚实说明**：以下条目主要针对基准库中既有的**字面形式化陈述**（部分与原帖意图存在范围差异，均在 `papers.json` / `llms.txt` 与对应论文 Scope 章节中以 `SCOPE CAVEAT` 明确标注）、教材习题勘误或局部引理验证。归档仅作完整记录，**不作为核心数学原创成果展示**。

| 题号 | 类型 | 内容与范围限定说明 | 规模 | Zenodo DOI / 仓库 |
| :--- | :-: | :--- | :-: | :--- |
| [`mo-138495`](https://mathoverflow.net/questions/138495) | 反例 | 在 N=3 处以 g = G₃F² 与 Eisenstein 对合给出 Monsky 模 2 零迹幂级数不相交陈述的反例（<sub>SCOPE CAVEAT: Refutes OMA.S_mo_138495.main (which enforces disjoint C+ and C- without 0 mod N) at N=3 via g = G_3 F^2; does NOT refute Paul Monsky's inclusive convention.</sub>） | 1,247L · 11p | [10.5281/zenodo.24772407](https://zenodo.org/records/24772407) · [monsky-trace-zero-mod2-power-series](https://github.com/h1neolzr7f/monsky-trace-zero-mod2-power-series) |
| [`mo-261580`](https://mathoverflow.net/questions/261580) | 反例 | 构造独立增量与共单调分位数两种耦合，证明边际与严格序 Y<X 不唯一决定低指数差值分布（<sub>Exact match to OMA.S_mo_261580.main; refutes uniqueness of difference law from marginals and Y < X.</sub>） | 304L · 11p | [10.5281/zenodo.24773559](https://zenodo.org/records/24773559) · [hypoexponential-difference-law-disproof](https://github.com/h1neolzr7f/hypoexponential-difference-law-disproof) |
| [`mo-182129`](https://mathoverflow.net/questions/182129) | 反例 | 以弧解析 1-形式 x³/(x²+y²) dx 给出低维拉回不足以判定微分形式实解析性的反例（<sub>Exact match to OMA.S_mo_182129.main.</sub>） | 279L · 11p | [10.5281/zenodo.24773567](https://zenodo.org/records/24773567) · [differential-form-smoothness-pullbacks-disproof](https://github.com/h1neolzr7f/differential-form-smoothness-pullbacks-disproof) |
| [`mo-124897`](https://mathoverflow.net/questions/124897) | 反例 | 以 (ℂ[X], d/dX) 与 ℂ[X²] 为反例，说明局部幂零导子关联分次代数的分次子代数未必可提升（<sub>Refutes the literal universal lifting statement in OMA.S_mo_124897.main via C[X^2] in C[X].</sub>） | 201L · 11p | [10.5281/zenodo.24773488](https://zenodo.org/records/24773488) · [graded-subalgebra-lnd-lifting-disproof](https://github.com/h1neolzr7f/graded-subalgebra-lnd-lifting-disproof) |
| [`mo-331407`](https://mathoverflow.net/questions/331407) | 证明 | 以两阶段 Leibniz 法则建立对数有理函数 n 阶导数的显式上界，并用 60 位泰勒喷射核验（<sub>Exact match to OMA.S_mo_331407.main (explicit Leibniz-rule upper bound).</sub>） | 192L · 11p | [10.5281/zenodo.24773498](https://zenodo.org/records/24773498) · [iterated-leibniz-log-rational-bound](https://github.com/h1neolzr7f/iterated-leibniz-log-rational-bound) |
| [`mo-271194`](https://mathoverflow.net/questions/271194) | 证明 | 在 Skolem–Mahler–Lech 算术级数覆盖假设下，证明代数线性递推非退化射影零除子点的有限性（<sub>SCOPE CAVEAT: Assumes the Skolem-Mahler-Lech covering theorem as an input hypothesis in OMA.S_mo_271194.main and formalizes the Vandermonde elimination step.</sub>） | 166L · 11p | [10.5281/zenodo.24774180](https://zenodo.org/records/24774180) · [skolem-mahler-lech-nondegenerate-projective](https://github.com/h1neolzr7f/skolem-mahler-lech-nondegenerate-projective) |
| [`mo-441514`](https://mathoverflow.net/questions/441514) | 反例 | 以布尔或写作单子构造允许非平凡 Quine 截面的非自由多项式单子，证伪自由性判别猜想（<sub>Refutes the literal natural-section freeness statement OMA.S_mo_441514.main using a Boolean-OR writer monad.</sub>） | 157L · 11p | [10.5281/zenodo.24774307](https://zenodo.org/records/24774307) · [polynomial-functor-free-monad-disproof](https://github.com/h1neolzr7f/polynomial-functor-free-monad-disproof) |
| [`mo-92533`](https://mathoverflow.net/questions/92533) | 反例 | 以示性函数 1_{[0,1]} 证伪径向平均 L¹ 平移逼近必须要求 Fourier 变换处处非零的命题（<sub>SCOPE CAVEAT: Refutes OMA.S_mo_92533.main at n = 1 using indicator 1_{[0,1]} where SO(1) is trivial (higher-dimensional ball indicators also refute it).</sub>） | 127L · 11p | [10.5281/zenodo.24774195](https://zenodo.org/records/24774195) · [radial-average-l1-fourier-disproof](https://github.com/h1neolzr7f/radial-average-l1-fourier-disproof) |
| [`mo-480706`](https://mathoverflow.net/questions/480706) | 证明 | 建立网格角到角哈密顿路径集合与递归计数函数的显式双射等价（OEIS A001184）（<sub>SCOPE CAVEAT: Proves equivalence between corner-to-corner grid Hamiltonian paths and the recursive continuation count; closed-form/asymptotic constant remains open.</sub>） | 126L · 11p | [10.5281/zenodo.24774118](https://zenodo.org/records/24774118) · [grid-hamiltonian-corner-paths](https://github.com/h1neolzr7f/grid-hamiltonian-corner-paths) |
| [`mo-499696`](https://mathoverflow.net/questions/499696) | 反例 | 在紧空间 [0,1] 中以 (0,1] 给出 Görtz–Wedhorn 习题 10.28(a) 在一般准紧空间不成立的反例（<sub>Refutes OMA.S_mo_499696.main using (0,1] inside compact [0,1] (missing Noetherian/spectral hypothesis).</sub>） | 124L · 11p | [10.5281/zenodo.24774373](https://zenodo.org/records/24774373) · [constructible-vs-globally-constructible-disproof](https://github.com/h1neolzr7f/constructible-vs-globally-constructible-disproof) |
| [`mo-26365`](https://mathoverflow.net/questions/26365) | 反例 | 构造 3×3 三次幂零 Jacobi 迭代阵（任意初值 3 步收敛），证明加非负象限投影后呈指数发散（<sub>SCOPE CAVEAT: Refutes OMA.S_mo_26365.main (Projected Jacobi without symmetry/PD assumptions) via a 3x3 nilpotent matrix; differs from the original MO Projected Gauss-Seidel context.</sub>） | 110L · 11p | [10.5281/zenodo.24774645](https://zenodo.org/records/24774645) · [projected-jacobi-iteration-divergence](https://github.com/h1neolzr7f/projected-jacobi-iteration-divergence) |
| [`mo-460923`](https://mathoverflow.net/questions/460923) | 反例 | 取抛物剪切矩阵与 diag(6/5, 5/6)，证明单位阵在 SL₂(ℝ)/SO(2) 中不最小化对称空间位移（<sub>Exact match to OMA.S_mo_460923.main.</sub>） | 105L · 11p | [10.5281/zenodo.24774524](https://zenodo.org/records/24774524) · [symmetric-space-sl-displacement-disproof](https://github.com/h1neolzr7f/symmetric-space-sl-displacement-disproof) |
| [`mo-368779`](https://mathoverflow.net/questions/368779) | 证明 | 证明基于 Knaster–Tarski 闭包的可执行搜索对非对称分离有向图最大交互数问题的正确性与最优性（<sub>Verifies soundness and optimality of the finite search procedure in OMA.S_mo_368779.main.</sub>） | 82L · 11p | [10.5281/zenodo.24774528](https://zenodo.org/records/24774528) · [directed-graph-reachability-interactions](https://github.com/h1neolzr7f/directed-graph-reachability-interactions) |

## 成员与 ORCID

| 署名 | ORCID | 备注 |
| :--- | :--- | :--- |
| `litangking` | [0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X) | 通讯作者 |
| `yv bian` | [0009-0002-6149-1264](https://orcid.org/0009-0002-6149-1264) | 共同作者 |
| `hanhai bei` | [0009-0002-3372-995X](https://orcid.org/0009-0002-3372-995X) | 共同作者 |
| `freeman` | [0009-0004-0913-7297](https://orcid.org/0009-0004-0913-7297) | 共同作者 |
| `12gg` | [0009-0001-2046-7703](https://orcid.org/0009-0001-2046-7703) | 共同作者 |
| `YAN SANG` | [0009-0001-8935-8572](https://orcid.org/0009-0001-8935-8572) | 共同作者 |
| `JKLORI` | [0009-0003-8860-3972](https://orcid.org/0009-0003-8860-3972) | 共同作者 |
| `zorda` | [0009-0003-7762-847X](https://orcid.org/0009-0003-7762-847X) | 共同作者（第 14 篇起） |
| `Jasm1ne` | [0009-0002-4589-3749](https://orcid.org/0009-0002-4589-3749) | 共同作者（第 22 篇起） |

## 许可与引用

- 预印本 PDF 与文字说明采用 [CC-BY-4.0](https://creativecommons.org/licenses/by/4.0/) 许可；Lean 4 源码、验证脚本与本索引站代码采用 [MIT](LICENSE) 许可。
- 每篇独立仓库均附有 `CITATION.cff` 与 `.zenodo.json`，也可直接在[在线索引页](https://h1neolzr7f.github.io/litang-academic-club/)复制对应 BibTeX。
