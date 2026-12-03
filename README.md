# 理塘学术俱乐部 · Litang Academic Club

[![Verify 37 Repos & DOIs](https://github.com/h1neolzr7f/litang-academic-club/actions/workflows/verify-catalog.yml/badge.svg)](https://github.com/h1neolzr7f/litang-academic-club/actions/workflows/verify-catalog.yml)
[![Zenodo Community](https://img.shields.io/badge/Zenodo-Community%20(37)-1682d4.svg)](https://zenodo.org/communities/litang-academic-club/)
[![Online Index](https://img.shields.io/badge/Index-GitHub%20Pages-2f6f4e.svg)](https://h1neolzr7f.github.io/litang-academic-club/)
[![License: CC BY 4.0](https://img.shields.io/badge/Preprints-CC%20BY%204.0-lightgrey.svg)](https://creativecommons.org/licenses/by/4.0/)
[![License: MIT](https://img.shields.io/badge/Code-MIT-blue.svg)](https://opensource.org/licenses/MIT)

这里是 **理塘学术俱乐部（Litang Academic Club）** 的形式化数学笔记与预印本索引仓库。

我们是一群对形式化数学与计算机辅助证明感兴趣的爱好者和工程开发者，利用业余与实验时间，选取 MathOverflow 与 OEIS 中一些公开或尚未形式化的问题，尝试在 **Lean 4 + Mathlib** 中完成可机械检验的证明或反例，并尽量为每篇工作附上纯 Python 标准库的独立复核脚本与文字说明，归档于 [Zenodo](https://zenodo.org/communities/litang-academic-club/) 方便社区查阅、复现和指正。

<sub>A small independent group writing Lean 4 formalization notes and companion verification scripts for selected problems from MathOverflow and OEIS, archived as open-access Zenodo preprints with public GitHub Actions CI verification.</sub>

- **在线检索页（SSR 静态预渲染 + BibTeX + `llms.txt`）**：[h1neolzr7f.github.io/litang-academic-club](https://h1neolzr7f.github.io/litang-academic-club/)（AI/脚本直读：[llms.txt](https://h1neolzr7f.github.io/litang-academic-club/llms.txt) · [papers.json](https://h1neolzr7f.github.io/litang-academic-club/papers.json)）
- **Zenodo 官方合集主页（CERN）**：[zenodo.org/communities/litang-academic-club](https://zenodo.org/communities/litang-academic-club/)
- **第三方公开上游提交记录**：[lefttosolve2/open-math-agents PRs](https://github.com/lefttosolve2/open-math-agents/pulls/h1neolzr7f)（全部 37 篇均有公开对应 PR）
- **当前归档**：37 篇 Zenodo 预印本（24 篇正面证明、13 篇反例，共 37,605 行 Lean 4 代码、395 页 PDF）
- **通讯联系**：`litangking`（ORCID: [0009-0004-8721-354X](https://orcid.org/0009-0004-8721-354X) · `dinglitangking@gmail.com`）

## 独立复核方式（Zero-Trust Verification）

本仓库配置了公开的 [GitHub Actions 自动化验证流水线](https://github.com/h1neolzr7f/litang-academic-club/actions/workflows/verify-catalog.yml)，由 GitHub 托管的独立 Ubuntu 环境自动完成三项公开检查：
1. **全球 DOI 解析核验**：逐一验证 37 枚 DOI 在 CERN Zenodo / DataCite 的可解析状态；
2. **Lean 4 纯净度与哈希校验**：重新拉取全部 37 个公开仓库，核对 `lean/*.lean` 的 SHA-256 指纹并扫描确认零 `sorry` / `admit` / 自定义 `axiom` / `native_decide`；
3. **独立第二轨复核**：在干净环境中执行全部 37 个仓库自带的零第三方依赖 Python 验证脚本。

```bash
# 示例：本地零依赖复核 H(4,6) 度量维数 = 10（约 0.2 秒）
git clone https://github.com/h1neolzr7f/hamming-h46-metric-dimension.git && cd hamming-h46-metric-dimension
python3 scripts/01_verify_independent.py
```

## 范围与说明（Scope & Notes）

- **性质定位**：本索引所列均是公开发布在 Zenodo 的预印本与形式化代码归档，**尚未经过传统学术期刊的同行评审**，定位为开放笔记与可复现材料，欢迎同行批评指正。
- **检验边界**：所有 Lean 4 文件均避免 `sorry`、`admit`、自定义 `axiom` 与 `native_decide`，仅依赖 Lean 4 标准基础公理（`propext`、`Classical.choice`、`Quot.sound`）。
- **反例语境说明**：部分反例（标注 `反例` / `OMA.disproof`）针对的是社区既有的字面形式化陈述；若字面形式化与原帖语境存在细微差别，我们都在对应论文的 Scope / Remark 章节中如实标明。

## 预印本索引（按学科分类）

### 组合、图论与离散几何（9 篇）
<sub>Combinatorics, Graph Theory & Discrete Geometry</sub>

| 题号 | 类型 | 内容简述 | 规模 | Zenodo DOI | 仓库 / 上游 PR |
| :--- | :-: | :--- | :-: | :--- | :--- |
| [`mo-514640`](https://mathoverflow.net/questions/514640) | 证明 | 确定四维六进制汉明图 H(4,6) 的精确度量维数为 10（显式 10 词分辨集 + 275 轮廓下界） | 9p · 3,720L | [10.5281/zenodo.24770116](https://zenodo.org/records/24770116) | [hamming-h46-metric-dimension](https://github.com/h1neolzr7f/hamming-h46-metric-dimension) · [PR #186434](https://github.com/lefttosolve2/open-math-agents/pull/186434) |
| [`oeis-a035319`](https://oeis.org/A035319) | 证明 | 以迭代 Chapuy 3-轮换双射给出亏格 n 单顶点单面有向地图计数公式 (4n-1)!!/(2n+1) 的纯组合证明 | 11p · 3,344L | [10.5281/zenodo.24771374](https://zenodo.org/records/24771374) | [one-face-orientable-maps-harer-zagier](https://github.com/h1neolzr7f/one-face-orientable-maps-harer-zagier) · [PR #184754](https://github.com/lefttosolve2/open-math-agents/pull/184754) |
| [`mo-110769`](https://mathoverflow.net/questions/110769) | 证明 | 建立排列型一致性哈希（平衡桶排列）的五条负载偏差与有限桶障碍定理 | 11p · 2,843L | [10.5281/zenodo.24770129](https://zenodo.org/records/24770129) | [balanced-bucket-permutations](https://github.com/h1neolzr7f/balanced-bucket-permutations) · [PR #186381](https://github.com/lefttosolve2/open-math-agents/pull/186381) |
| [`mo-297137`](https://mathoverflow.net/questions/297137) | 证明 | 证明平面 n 点集最小角的最大值为 π/n，且等号仅在正 n 边形取到 | 9p · 1,621L | [10.5281/zenodo.24770708](https://zenodo.org/records/24770708) | [planar-point-sets-minimum-angle](https://github.com/h1neolzr7f/planar-point-sets-minimum-angle) · [PR #185752](https://github.com/lefttosolve2/open-math-agents/pull/185752) |
| [`mo-474314`](https://mathoverflow.net/questions/474314) | 反例 | 构造 48 顶点、177 边、最小度 7 且色数为 6 的直线 1-平面图，否定 5-可着色猜想 | 9p · 1,422L | [10.5281/zenodo.24770135](https://zenodo.org/records/24770135) | [five-colorable-1-planar-graphs](https://github.com/h1neolzr7f/five-colorable-1-planar-graphs) · [PR #185569](https://github.com/lefttosolve2/open-math-agents/pull/185569) |
| [`mo-433260`](https://mathoverflow.net/questions/433260) | 证明 | 在 9 阶 Hall 平移平面中构造固定同一 13 点 Baer 子平面的两个不同 Baer 对合 | 11p · 664L | [10.5281/zenodo.24772468](https://zenodo.org/records/24772468) | [baer-involutions-same-plane](https://github.com/h1neolzr7f/baer-involutions-same-plane) · [PR #185327](https://github.com/lefttosolve2/open-math-agents/pull/185327) |
| [`mo-415983`](https://mathoverflow.net/questions/415983) | 证明 | 证明超立方体 [0,1]^n 的 m 维对角截面至多有 2 + C(n,m)(2^m - 2) 个顶点 | 11p · 325L | [10.5281/zenodo.24772868](https://zenodo.org/records/24772868) | [hypercube-diagonal-section-vertices](https://github.com/h1neolzr7f/hypercube-diagonal-section-vertices) · [PR #185246](https://github.com/lefttosolve2/open-math-agents/pull/185246) |
| [`mo-480706`](https://mathoverflow.net/questions/480706) | 证明 | 建立网格角到角哈密顿路径集合与递归计数函数的显式双射等价（OEIS A001184） | 11p · 126L | [10.5281/zenodo.24774118](https://zenodo.org/records/24774118) | [grid-hamiltonian-corner-paths](https://github.com/h1neolzr7f/grid-hamiltonian-corner-paths) · [PR #185123](https://github.com/lefttosolve2/open-math-agents/pull/185123) |
| [`mo-368779`](https://mathoverflow.net/questions/368779) | 证明 | 证明基于 Knaster–Tarski 闭包的可执行搜索对非对称分离有向图最大交互数问题的正确性与最优性 | 11p · 82L | [10.5281/zenodo.24774528](https://zenodo.org/records/24774528) | [directed-graph-reachability-interactions](https://github.com/h1neolzr7f/directed-graph-reachability-interactions) · [PR #185027](https://github.com/lefttosolve2/open-math-agents/pull/185027) |

### 数论与序列理论（6 篇）
<sub>Number Theory & Sequences</sub>

| 题号 | 类型 | 内容简述 | 规模 | Zenodo DOI | 仓库 / 上游 PR |
| :--- | :-: | :--- | :-: | :--- | :--- |
| [`mo-375886`](https://mathoverflow.net/questions/375886) | 证明 | 证明 1/ζ(s) 在 s₀ = 1/3 + 14i 处 Aitken 型有限差分序列收敛到首个非平凡零点且实部为 1/2 | 11p · 5,234L | [10.5281/zenodo.24770165](https://zenodo.org/records/24770165) | [riemann-zeta-aitken-limit](https://github.com/h1neolzr7f/riemann-zeta-aitken-limit) · [PR #186443](https://github.com/lefttosolve2/open-math-agents/pull/186443) |
| [`oeis-a205532`](https://oeis.org/A205532) | 证明 | 利用有限域 Frobenius 塌缩与二次剩余，证明 Hasler 关于 OEIS A205532 与 A102295 的移位猜想 | 11p · 1,212L | [10.5281/zenodo.24771318](https://zenodo.org/records/24771318) | [oeis-a205532-prime-records](https://github.com/h1neolzr7f/oeis-a205532-prime-records) · [PR #185689](https://github.com/lefttosolve2/open-math-agents/pull/185689) |
| [`oeis-a172470`](https://oeis.org/A172470) | 证明 | 结合复 Lambert W 虚部阶梯界与 1/ln 2 的 Farey 逼近，证明 A172468 的相邻差值仅取 {9, 52, 61} | 11p · 833L | [10.5281/zenodo.24772525](https://zenodo.org/records/24772525) | [oeis-a172470-three-gaps](https://github.com/h1neolzr7f/oeis-a172470-three-gaps) · [PR #185470](https://github.com/lefttosolve2/open-math-agents/pull/185470) |
| [`mo-143065`](https://mathoverflow.net/questions/143065) | 证明 | 在 ℤ[(1+√-11)/2] 中证明对 (-3+4ω, -5+2ω) 最优欧几里得除法为 5 步，而任意最小余数链恒为 6 步 | 10p · 361L | [10.5281/zenodo.24773040](https://zenodo.org/records/24773040) | [euclidean-algorithm-minimal-remainder-nonoptimal](https://github.com/h1neolzr7f/euclidean-algorithm-minimal-remainder-nonoptimal) · [PR #185259](https://github.com/lefttosolve2/open-math-agents/pull/185259) |
| [`mo-484164`](https://mathoverflow.net/questions/484164) | 证明 | 刻画二元 Laurent 多项式环极大理想在全环面与单元素缩放下的轨道传递性与非有限性 | 11p · 250L | [10.5281/zenodo.24773607](https://zenodo.org/records/24773607) | [laurent-torus-orbit-finiteness](https://github.com/h1neolzr7f/laurent-torus-orbit-finiteness) · [PR #185231](https://github.com/lefttosolve2/open-math-agents/pull/185231) |
| [`mo-271194`](https://mathoverflow.net/questions/271194) | 证明 | 在 Skolem–Mahler–Lech 算术级数覆盖假设下，证明代数线性递推非退化射影零除子点的有限性 | 11p · 166L | [10.5281/zenodo.24774180](https://zenodo.org/records/24774180) | [skolem-mahler-lech-nondegenerate-projective](https://github.com/h1neolzr7f/skolem-mahler-lech-nondegenerate-projective) · [PR #185179](https://github.com/lefttosolve2/open-math-agents/pull/185179) |

### 代数、群论与代数几何（6 篇）
<sub>Algebra, Group Theory & Algebraic Geometry</sub>

| 题号 | 类型 | 内容简述 | 规模 | Zenodo DOI | 仓库 / 上游 PR |
| :--- | :-: | :--- | :-: | :--- | :--- |
| [`mo-138495`](https://mathoverflow.net/questions/138495) | 反例 | 在 N=3 处以 g = G₃F² 与 Eisenstein 对合给出 Monsky 模 2 零迹幂级数不相交陈述的反例 | 11p · 1,247L | [10.5281/zenodo.24772407](https://zenodo.org/records/24772407) | [monsky-trace-zero-mod2-power-series](https://github.com/h1neolzr7f/monsky-trace-zero-mod2-power-series) · [PR #185695](https://github.com/lefttosolve2/open-math-agents/pull/185695) |
| [`mo-443843`](https://mathoverflow.net/questions/443843) | 反例 | 在 sl₂(ℂ)×sl₂(ℂ) 中构造 3 维极大幂幺子代数模，否定限制表示直和项猜想 | 11p · 996L | [10.5281/zenodo.24771425](https://zenodo.org/records/24771425) | [unipotent-restriction-direct-summands](https://github.com/h1neolzr7f/unipotent-restriction-direct-summands) · [PR #185512](https://github.com/lefttosolve2/open-math-agents/pull/185512) |
| [`mo-156682`](https://mathoverflow.net/questions/156682) | 证明 | 从零证明 SL₅(𝔽₁₇) 单性并在其中实现 8 阶循环子群的非对称 7-共轭类融合模式 | 11p · 706L | [10.5281/zenodo.24772427](https://zenodo.org/records/24772427) | [cyclic-order8-fusion-pattern](https://github.com/h1neolzr7f/cyclic-order8-fusion-pattern) · [PR #185363](https://github.com/lefttosolve2/open-math-agents/pull/185363) |
| [`mo-499500`](https://mathoverflow.net/questions/499500) | 反例 | 借助自由代数短词典序与单卵石双模拟，证明含幺环中迫使交换性的单变量一阶语句无最大元 | 11p · 549L | [10.5281/zenodo.24772986](https://zenodo.org/records/24772986) | [ring-commutativity-one-variable-sentence](https://github.com/h1neolzr7f/ring-commutativity-one-variable-sentence) · [PR #185312](https://github.com/lefttosolve2/open-math-agents/pull/185312) |
| [`mo-124897`](https://mathoverflow.net/questions/124897) | 反例 | 以 (ℂ[X], d/dX) 与 ℂ[X²] 为反例，说明局部幂零导子关联分次代数的分次子代数未必可提升 | 11p · 201L | [10.5281/zenodo.24773488](https://zenodo.org/records/24773488) | [graded-subalgebra-lnd-lifting-disproof](https://github.com/h1neolzr7f/graded-subalgebra-lnd-lifting-disproof) · [PR #185179](https://github.com/lefttosolve2/open-math-agents/pull/185179) |
| [`mo-499696`](https://mathoverflow.net/questions/499696) | 反例 | 在紧空间 [0,1] 中以 (0,1] 给出 Görtz–Wedhorn 习题 10.28(a) 在一般准紧空间不成立的反例 | 11p · 124L | [10.5281/zenodo.24774373](https://zenodo.org/records/24774373) | [constructible-vs-globally-constructible-disproof](https://github.com/h1neolzr7f/constructible-vs-globally-constructible-disproof) · [PR #185096](https://github.com/lefttosolve2/open-math-agents/pull/185096) |

### 拓扑与微分几何（5 篇）
<sub>Topology & Differential Geometry</sub>

| 题号 | 类型 | 内容简述 | 规模 | Zenodo DOI | 仓库 / 上游 PR |
| :--- | :-: | :--- | :-: | :--- | :--- |
| [`mo-430056`](https://mathoverflow.net/questions/430056) | 证明 | 以 Šura-Bura 分离、砖墙回路与缠绕数初等证明 2-球面开圆盘并补集的 Jordan 曲线分离准则 | 10p · 2,042L | [10.5281/zenodo.24770666](https://zenodo.org/records/24770666) | [sphere-disk-complement-jordan](https://github.com/h1neolzr7f/sphere-disk-complement-jordan) · [PR #185781](https://github.com/lefttosolve2/open-math-agents/pull/185781) |
| [`mo-497814`](https://mathoverflow.net/questions/497814) | 证明 | 基于 Bullett–Macdonald 恒等式证明模 2 Steenrod 代数保长 Adem 展开的尾指标下界 j_k ≥ i_k | 9p · 1,807L | [10.5281/zenodo.24770151](https://zenodo.org/records/24770151) | [steenrod-adem-tail-index](https://github.com/h1neolzr7f/steenrod-adem-tail-index) · [PR #185735](https://github.com/lefttosolve2/open-math-agents/pull/185735) |
| [`mo-423475`](https://mathoverflow.net/questions/423475) | 证明 | 绕开 Sard 定理，以定量鸽巢避碰与光滑隆起覆盖证明任意正维无边流形存在到 ℝ² 的微分非零映射 | 11p · 740L | [10.5281/zenodo.24772477](https://zenodo.org/records/24772477) | [manifold-nonvanishing-differential-r2](https://github.com/h1neolzr7f/manifold-nonvanishing-differential-r2) · [PR #185454](https://github.com/lefttosolve2/open-math-agents/pull/185454) |
| [`mo-447546`](https://mathoverflow.net/questions/447546) | 反例 | 在 [0,1]→ℝ 上以 f(t)=t(sin²(1/t)+t) 给出单点可缩纤维下局部纤维弱同伦等价的反例 | 11p · 378L | [10.5281/zenodo.24772992](https://zenodo.org/records/24772992) | [locally-weakly-contractible-disproof](https://github.com/h1neolzr7f/locally-weakly-contractible-disproof) · [PR #185269](https://github.com/lefttosolve2/open-math-agents/pull/185269) |
| [`mo-182129`](https://mathoverflow.net/questions/182129) | 反例 | 以弧解析 1-形式 x³/(x²+y²) dx 给出低维拉回不足以判定微分形式实解析性的反例 | 11p · 279L | [10.5281/zenodo.24773567](https://zenodo.org/records/24773567) | [differential-form-smoothness-pullbacks-disproof](https://github.com/h1neolzr7f/differential-form-smoothness-pullbacks-disproof) · [PR #185870](https://github.com/lefttosolve2/open-math-agents/pull/185870) |

### 分析与对称空间几何（4 篇）
<sub>Analysis & Symmetric Spaces</sub>

| 题号 | 类型 | 内容简述 | 规模 | Zenodo DOI | 仓库 / 上游 PR |
| :--- | :-: | :--- | :-: | :--- | :--- |
| [`mo-173212`](https://mathoverflow.net/questions/173212) | 证明 | 以受控配对测度与一致偏差界证明交替循环多重积分在 (a,b)→(0,-1) 时的二维联合渐近极限 | 11p · 1,109L | [10.5281/zenodo.24771324](https://zenodo.org/records/24771324) | [circular-multiple-integral-asymptotics](https://github.com/h1neolzr7f/circular-multiple-integral-asymptotics) · [PR #185711](https://github.com/lefttosolve2/open-math-agents/pull/185711) |
| [`mo-331407`](https://mathoverflow.net/questions/331407) | 证明 | 以两阶段 Leibniz 法则建立对数有理函数 n 阶导数的显式上界，并用 60 位泰勒喷射核验 | 11p · 192L | [10.5281/zenodo.24773498](https://zenodo.org/records/24773498) | [iterated-leibniz-log-rational-bound](https://github.com/h1neolzr7f/iterated-leibniz-log-rational-bound) · [PR #185212](https://github.com/lefttosolve2/open-math-agents/pull/185212) |
| [`mo-92533`](https://mathoverflow.net/questions/92533) | 反例 | 以示性函数 1_{[0,1]} 证伪径向平均 L¹ 平移逼近必须要求 Fourier 变换处处非零的命题 | 11p · 127L | [10.5281/zenodo.24774195](https://zenodo.org/records/24774195) | [radial-average-l1-fourier-disproof](https://github.com/h1neolzr7f/radial-average-l1-fourier-disproof) · [PR #185110](https://github.com/lefttosolve2/open-math-agents/pull/185110) |
| [`mo-460923`](https://mathoverflow.net/questions/460923) | 反例 | 取抛物剪切矩阵与 diag(6/5, 5/6)，证明单位阵在 SL₂(ℝ)/SO(2) 中不最小化对称空间位移 | 11p · 105L | [10.5281/zenodo.24774524](https://zenodo.org/records/24774524) | [symmetric-space-sl-displacement-disproof](https://github.com/h1neolzr7f/symmetric-space-sl-displacement-disproof) · [PR #185110](https://github.com/lefttosolve2/open-math-agents/pull/185110) |

### 概率论与随机图（3 篇）
<sub>Probability & Random Graphs</sub>

| 题号 | 类型 | 内容简述 | 规模 | Zenodo DOI | 仓库 / 上游 PR |
| :--- | :-: | :--- | :-: | :--- | :--- |
| [`mo-467022`](https://mathoverflow.net/questions/467022) | 证明 | 经 Householder 锥与大圆切片证明球面均匀测度下多元多项式与维数无关的反集中常数 1/(10 max(d,1)) | 10p · 1,200L | [10.5281/zenodo.24770660](https://zenodo.org/records/24770660) | [sphere-polynomial-anticoncentration](https://github.com/h1neolzr7f/sphere-polynomial-anticoncentration) · [PR #185706](https://github.com/lefttosolve2/open-math-agents/pull/185706) |
| [`mo-131310`](https://mathoverflow.net/questions/131310) | 证明 | 以 BondAlgebra 与 Chernoff 界非渐近刻画 Erdős–Rényi 随机图中两固定顶点的局部边连通度 | 10p · 1,107L | [10.5281/zenodo.24770554](https://zenodo.org/records/24770554) | [random-graph-local-edge-connectivity](https://github.com/h1neolzr7f/random-graph-local-edge-connectivity) · [PR #186018](https://github.com/lefttosolve2/open-math-agents/pull/186018) |
| [`mo-261580`](https://mathoverflow.net/questions/261580) | 反例 | 构造独立增量与共单调分位数两种耦合，证明边际与严格序 Y<X 不唯一决定低指数差值分布 | 11p · 304L | [10.5281/zenodo.24773559](https://zenodo.org/records/24773559) | [hypoexponential-difference-law-disproof](https://github.com/h1neolzr7f/hypoexponential-difference-law-disproof) · [PR #185238](https://github.com/lefttosolve2/open-math-agents/pull/185238) |

### 序理论、范畴论与数值线性代数（4 篇）
<sub>Order Theory, Category Theory & Numerical Linear Algebra</sub>

| 题号 | 类型 | 内容简述 | 规模 | Zenodo DOI | 仓库 / 上游 PR |
| :--- | :-: | :--- | :-: | :--- | :--- |
| [`mo-339700`](https://mathoverflow.net/questions/339700) | 证明 | 借初等素滤子 Priestley 对偶构造 ω 上 2^{ℵ₀} 个两两不同构但任意闭区间均与自身同构的分配格 | 11p · 1,532L | [10.5281/zenodo.24771352](https://zenodo.org/records/24771352) | [interval-isomorphic-countable-lattices](https://github.com/h1neolzr7f/interval-isomorphic-countable-lattices) · [PR #185713](https://github.com/lefttosolve2/open-math-agents/pull/185713) |
| [`mo-281713`](https://mathoverflow.net/questions/281713) | 证明 | 证明截断与无穷矩阵 Neumann 级数最佳 Loewner 比较因子的精确下确界可达性与双边乘性界 | 11p · 390L | [10.5281/zenodo.24773003](https://zenodo.org/records/24773003) | [matrix-neumann-partial-sum-loewner](https://github.com/h1neolzr7f/matrix-neumann-partial-sum-loewner) · [PR #185284](https://github.com/lefttosolve2/open-math-agents/pull/185284) |
| [`mo-441514`](https://mathoverflow.net/questions/441514) | 反例 | 以布尔或写作单子构造允许非平凡 Quine 截面的非自由多项式单子，证伪自由性判别猜想 | 11p · 157L | [10.5281/zenodo.24774307](https://zenodo.org/records/24774307) | [polynomial-functor-free-monad-disproof](https://github.com/h1neolzr7f/polynomial-functor-free-monad-disproof) · [PR #185096](https://github.com/lefttosolve2/open-math-agents/pull/185096) |
| [`mo-26365`](https://mathoverflow.net/questions/26365) | 反例 | 构造 3×3 三次幂零 Jacobi 迭代阵（任意初值 3 步收敛），证明加非负象限投影后呈指数发散 | 11p · 110L | [10.5281/zenodo.24774645](https://zenodo.org/records/24774645) | [projected-jacobi-iteration-divergence](https://github.com/h1neolzr7f/projected-jacobi-iteration-divergence) · [PR #185089](https://github.com/lefttosolve2/open-math-agents/pull/185089) |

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
