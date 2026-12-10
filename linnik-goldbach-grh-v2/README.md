# 显式 Linnik–Goldbach 界：十八次矩与十二个二的幂

**ZHE WEI** · [中文论文](paper/linnik-zh.pdf) · [English paper](paper/linnik-en.pdf) · [English abstract](#english)

## v2 更新说明

v2 将更紧的 $C_{\rm pair}$ 上界用于十八幂和十七幂的预算，并在 Lean 中补上了从格点端点到整个区间的推导。

| 幂数 | v1 有限段上界 | v2 有限段上界 | v2 无限尾段上界 |
| --- | ---: | ---: | ---: |
| 18 | 0.912918 | **0.758733** | 0.479378 |
| 17 | 0.959102 | **0.773545** | 0.515262 |

计算现在逐格使用精确的 Selberg 筛权范数 $D_s/G_s$。十八幂和十七幂的最坏预算所在小格中，$C_{\rm pair}$ 的上界分别是 **5.667228** 和 **5.651134**。原文的 $m_9$ 和 $\varepsilon_N$ 沿用原定义，十八幂矩不等式的统一余量从 $0.087082$ 提高到 **$0.241267$**。

**格点间的包络已接入 Lean。** 内核证明整数小格无缝覆盖，并逐因子比较：$\log N$ 取右端点，$1/\sqrt N$ 和 $1/N$ 取左端点，因此无需假定总预算单调。`CellEnclosure.toSlab` 将这些比较与逐格的有理预算结合，推出 `SlabEnclosure`。点态解析估计和端点的外向舍入数值证书仍由论文和 Python 核验程序提供。

[v1 项目目录](../linnik-goldbach-grh)

## 摘要

本文改进 Luo、Song 等人的[十八幂全域归约（arXiv:2611.38910v1）](https://arxiv.org/abs/2611.38910v1)中的高段估计：保留原文的 $m_9(N)$ 与 $\varepsilon_N$，通过主次弧的二次矩扣减和独立的主弧高次矩估计，证明原文式 (1.10)，并给出统一余量 $0.241267$。直接估计十七幂表示系数，可在有限桥上方得到恰好十七幂的表示。对[十二幂归约手稿](https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/1%2B1/manuscript/linnik_goldbach_all_range.tex)，本文用二进制有理点邻域的 $L^2$ 估计和短位移计数，证明 Fejér-3 带符号表示系数所需的严格下界。三项有限区间估计均使用精确的 Selberg 筛权范数、逐格的二次矩界和混合端点包络；非负转移矩阵的比较覆盖无穷尾段。

高段证明只需狄利克雷广义黎曼假设（GRH）作为零点位置输入。引用 [Levent Alpöge 与 Claude 的狄利克雷 GRH 证明](https://github.com/lsernau/grh-lean/tree/72fead1/grh-compact)（亦见 [Baiying Liu 的书面证明](https://arxiv.org/abs/2611.38136v2)），再接上 Oliveira e Silva、Herzog 和 Pardi [已发表的 $4\cdot10^{18}$ 以内二元哥德巴赫验证](https://doi.org/10.1090/S0025-5718-2013-02787-1)，得到**无条件的全域结论：每个偶数 $N\ge4$ 是两个素数与至多十二个二的正整数次幂之和；每个偶数 $N\ge28$ 可用恰好十二幂。** 这里的幂允许重复，指数至少为 $1$。

## 定理与数值余量

设 $H_r=4\cdot10^{18}+(2^{r+1}-2)2^{61}$。

- **十八幂：** 每个偶数 $N\ge2^{79}$ 满足 $m_9(N)\le2(1-\varepsilon_N)^2-0.241267$，覆盖 $N>H_{18}$。
- **十七幂：** 对 $N>H_{17}=604462298121296159965184$，十七幂归一化表示系数为正。
- **十二幂：** 对 $N>H_{12}=18888854245460153466880$，所选带符号系数超过短位移贡献的绝对上界。

对 $r=12,17,18$，有限桥把恰好 $r$ 幂的结论接至每个偶数 $N\ge 2r+4$；其余偶数 $N\ge4$ 由有限验证直接覆盖。下表的预算以 $1$ 为临界值；$L$ 是论文定义的二进制区间指标。

| 归一化预算 / Normalized budget | 有限段 / Finite slabs | 有限上界 / Finite upper bound | 尾段 / Tail $L\ge120$ |
|---|---:|---:|---:|
| $m_9+4\varepsilon_N-1$ | 76–119 | 0.758733 | 0.479378 |
| 十七幂损失 / Seventeen-power loss | 75–119 | 0.773545 | 0.515262 |
| 十二幂损失（含短位移） / Twelve-power loss (including short shifts) | 71–119 | 0.971755 | 0.812380 |

## 文件索引

| 文件 | 用途 |
|---|---|
| [`paper/linnik-zh.tex`](paper/linnik-zh.tex)、[`paper/linnik-en.tex`](paper/linnik-en.tex) | 中文和英文论文源码；同目录的 [`linnik-zh.pdf`](paper/linnik-zh.pdf)、[`linnik-en.pdf`](paper/linnik-en.pdf) 为编译版 |
| [`paper/common.tex`](paper/common.tex)、[`paper/references.tex`](paper/references.tex) | 两版共用的数学记号、排版设置和参考文献 |
| [`linnik-proof.md`](linnik-proof.md) | 十八幂、十七幂的计算附录：显式公式常数、筛与截断参数、有限格点及尾段锚点 |
| [`linnik12-proof.md`](linnik12-proof.md) | 十二幂计算附录：二进制弧、Fejér 相关和、筛权定点包络、分层参数及完整预算 |
| [`verify_linnik.py`](verify_linnik.py) | 区间算术和十八幂、十七幂核验 |
| [`verify_linnik12.py`](verify_linnik12.py) | 十二幂核验，复用 `verify_linnik.py` 的区间算术 |
| [`data/verify_linnik.out`](data/verify_linnik.out)、[`data/verify_linnik12.out`](data/verify_linnik12.out) | 两个程序的逐段输出和统一尾段上界 |
| [`Linnik.lean`](Linnik.lean) | Lean 库入口 |
| [`Linnik/DirichletGRH.lean`](Linnik/DirichletGRH.lean)、[`Linnik/Weights.lean`](Linnik/Weights.lean) | 狄利克雷 GRH 的精确命题；素数和、加权矩、系数和积分区域 |
| [`Linnik/FourierKernel.lean`](Linnik/FourierKernel.lean)、[`Linnik/ArcErrors.lean`](Linnik/ArcErrors.lean)、[`Linnik/Budget.lean`](Linnik/Budget.lean) | 正弦平方权的傅里叶核；平方替换界；主次弧耦合与带符号预算 |
| [`Linnik/ArithmeticBounds.lean`](Linnik/ArithmeticBounds.lean)、[`Linnik/Selberg.lean`](Linnik/Selberg.lean) | 有限阶数计数和带权幂和；筛权绝对值和恒等式 |
| [`Linnik/Transfer.lean`](Linnik/Transfer.lean)、[`Linnik/Enclosures.lean`](Linnik/Enclosures.lean) | 离散分层和矩阵尾界；整数格覆盖、混合端点包络与次弧密度的端点比较 |
| [`Linnik/CellTable.lean`](Linnik/CellTable.lean)、[`Linnik/Checkpoints.lean`](Linnik/Checkpoints.lean)、[`scripts/check-checkpoints.py`](scripts/check-checkpoints.py) | 319 个有限格（归入 138 段）与 3 个尾段的有理预算；由核验输出复建并比对 Lean 表 |
| [`Linnik/Splitting.lean`](Linnik/Splitting.lean)、[`Linnik/Bridge.lean`](Linnik/Bridge.lean)、[`Linnik/Composition.lean`](Linnik/Composition.lean) | 幂的拆分、有限桥、解析输入及顶层表示定理的组合 |
| [`Linnik/Axioms.lean`](Linnik/Axioms.lean)、[`data/lean-audit.out`](data/lean-audit.out) | 主要引理与顶层定理的公理审计及其输出 |
| [`lean-toolchain`](lean-toolchain)、[`lakefile.toml`](lakefile.toml)、[`lake-manifest.json`](lake-manifest.json) | Lean 4.36.0、Lake 工程及固定的 Mathlib 版本和传递依赖 |
| [`scripts/check-lean.ps1`](scripts/check-lean.ps1)、[`.gitignore`](.gitignore) | Windows 串行低工作集编译；排除本地构建产物 |

## 验证顺序

1. **读定理与解析推导。** 先读任一语言的论文，按对应计算附录追踪显式公式、筛法、主弧上下界和分层预算。外部数学输入有固定引用：GRH 的具体定理是 [`LFunction_ne_zero_of_half_lt_re`](https://github.com/lsernau/grh-lean/blob/72fead1/grh-compact/src/Main.lean)；有限桥所用的验证范围是 $4\le N\le4\cdot10^{18}$ 的偶数。两个 Python 程序核验本文的估计，不重跑该有限哥德巴赫验证。
2. **复算区间预算。** 在仓库根目录用 Python 3.11 或更新版本运行以下命令。无需安装第三方包；将结果与 `data/` 中相应输出比较。

   ```sh
   python -B verify_linnik.py
   python -B verify_linnik12.py
   python -B scripts/check-checkpoints.py
   ```

3. **编译 Lean 并核对公理。** 在安装 Elan 后，于仓库根目录执行：

   ```sh
   lake exe cache get
   lake build Linnik
   lake env lean Linnik/Axioms.lean
   ```

   `CellEnclosure.toSlab` 在 Lean 内从逐格点态解析估计、端点数值证书及尾段逐步比较推出 `SlabEnclosure`。内核证明整数格的连续覆盖，证明把 $\log N$ 取在右端点、把 $1/\sqrt N$ 和 $1/N$ 取在左端点确实包住整个小格，再比较逐格有理值与整段最大值。`Moment18Input` 和 `DirectInput` 用这一逐段结论合成表示定理；`Reflection18` 接收原文反射引理。显式公式、产生逐格点态界的解析估计和端点处超越函数的外向数值包络仍由论文、计算附录和 Python 提供。GRH 定理以文献引用接入数学证明。

   Windows 可改用下列串行方式复用已有依赖缓存（两个路径均应指向本机实际位置）。默认给每个 Lean 进程设 640 MiB 工作集上限，由系统分页承接额外内存。

   ```powershell
   $lean = 'X:\lean\bin\lean.exe'
   $packages = 'X:\cache\.lake\packages'
   .\scripts\check-lean.ps1 -Lean $lean -Packages $packages
   .\scripts\check-lean.ps1 -Lean $lean -Packages $packages -Files 'Linnik/Axioms.lean'
   ```

4. **重建论文（可选）。** 在 `paper/` 下用 TeX Live 分别运行两遍 `pdflatex linnik-en.tex` 和 `xelatex linnik-zh.tex`；中文需要 `ctex` 与 Fandol 字体。也可分别运行 `tectonic linnik-en.tex` 和 `tectonic linnik-zh.tex`。两版共用的源文件都在同一目录。

<a id="english"></a>
## English

**Abstract.** We prove the high-range inequality (1.10) in the [eighteen-power reduction of Luo, Song et al.](https://arxiv.org/abs/2611.38910v1), retaining the original $m_9(N)$ and $\varepsilon_N$ and obtaining a uniform gap of $0.241267$ for even $N\ge2^{79}$. A direct coefficient estimate gives exactly seventeen powers above $H_{17}$. A dyadic-arc $L^2$ estimate and a short-shift bound give exactly twelve above $H_{12}$, completing the [Fejér-3 reduction](https://github.com/Visio-Vanitas/buchstab-switching/blob/9142330da90196fe8044c5680ea243e362b4513f/1%2B1/manuscript/linnik_goldbach_all_range.tex). The finite bounds use the exact Selberg-weight norm, cell-specific quadratic bounds, and mixed-endpoint enclosures. Nonnegative transfer matrices give a uniform bound for the unbounded tail. Applying [the Dirichlet GRH theorem of Alpöge with Claude](https://github.com/lsernau/grh-lean/tree/72fead1/grh-compact) and the [published finite binary Goldbach verification](https://doi.org/10.1090/S0025-5718-2013-02787-1) gives unconditional all-range conclusions: at most twelve positive powers for every even integer $N\ge4$, and exactly twelve for every even integer $N\ge28$, in each case in addition to two primes.

**Verification order.** Read the [paper](paper/linnik-en.pdf) and the [18/17](linnik-proof.md) and [12](linnik12-proof.md) computational supplements. Run the two standard-library Python verifiers, compare their output with `data/`, and check the generated cell table with `scripts/check-checkpoints.py`. Then build `Linnik` and run `Linnik/Axioms.lean` as above. Lean derives slab enclosures from the pointwise profiles and endpoint certificates using integer grid coverage, mixed-endpoint bounds, and rational row comparisons. The paper and Python supply the pointwise analytic estimates and transcendental endpoint certificates. The English and Chinese PDF builds use the local TeX sources in `paper/`.
