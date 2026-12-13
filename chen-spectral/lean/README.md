# Lean 形式证明

[陈氏定理的一个谱证明](../README.md)　·　[中文详本](../papers/zh/full.pdf)　·　[English full version](../papers/en/full.pdf)

[库入口](SpectralChen.lean) 导入计数、行系数极小化、两项同参数比较和固定模数的高导子分解。[Audit.lean](Audit.lean) 用自然数、素数与加乘法直接陈述存在性，用标准有限集的基数重述中心区间下界，再打印公开定理的类型与内核公理依赖。

## 从源码复核

在本目录运行。首次构建需要 Git、elan 和可用的 Mathlib 依赖。工具链由 [lean-toolchain](lean-toolchain) 固定为 Lean 4.36.0。[lakefile.toml](lakefile.toml) 在整个库关闭自动隐式参数，[lake-manifest.json](lake-manifest.json) 锁定依赖版本。Mathlib 使用 [fc4f59e577feb1a4956671bc04ac18aaaf8cd842](https://github.com/leanprover-community/mathlib4/tree/fc4f59e577feb1a4956671bc04ac18aaaf8cd842)。

```sh
lake exe cache get
lake build SpectralChen
lake env lean -DautoImplicit=false Audit.lean
```

第一步取得依赖的编译缓存。第二步从源码编译本项目。第三步检查 [Audit.lean](Audit.lean) 中的具体陈述。成功时 27 个 `#print axioms` 均只含 `propext`、`Classical.choice`、`Quot.sound`。检查定理时同时阅读类型和公理列表。前者列出调用者必须提供的前提，后者列出证明项依赖的公理。

要让 Lean 内核在空环境下重放入口的全部常量，包括库依赖，可再执行

```sh
lake env leanchecker --fresh -v SpectralChen
```

大型有理数见证保存在 Lean 源文件内。核验使用内核归约，无须从 Python 读取数据或运行外部判定程序。[独立计算](../certificates/README.md) 采用另一套网格，便于对照纸面积分。

## 公开定理

下列名称均位于 `SpectralChen` 命名空间。

| 名称 | 内容 |
| --- | --- |
| `ordinary_explicit` | 存在自然数阈值，所有达到阈值的偶数都有一种合法表示 |
| `PaperCount.sharp_statement` | 以素数为下标，保留整个中心互素窗的补集，得到分母 74 的严格下界 |
| `Audit.central_count` | [Audit.lean](Audit.lean) 中的推论。直接数出中心互素窗内满足两种素数表示之一的 $p$，给出高于 $N/(74\log^2 N)$ 的下界 |
| `RowMinimum.wave_minimum` | 固定配方参数，在全平面非负的补偿二次型约束下，给出实际行端系数的唯一极小性 |
| `matrix_limits` | 同一个偶数上的四项算术矩极限 |
| `signed_price` | 两个实际代价最终低于各自的校验值，保留符号后的净值严格大于 0.001627 |
| `sign_comparison` | 同一组数值界下，在交叉矩中逐项取绝对值，比较值低于 −0.000018 |
| `TwoFactor.comparison` | 第二因子带来的净增益大于 0.309 |
| `joint_comparison` | 用同一个阈值合并上述两项比较 |
| `Matrix.high_positive`、`Matrix.top_families` | 下界核的固定模数高导子贡献，以及两种素数参数族上的特化 |

### 量词、计数与常数

[存在性的类型](SpectralChen/Chen.lean) 可直接读成下式。

```lean
∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → Even N →
  ∃ p : ℕ, Nat.Prime p ∧
    ((∃ q : ℕ, Nat.Prime q ∧ N = p + q) ∨
     ∃ q r : ℕ, Nat.Prime q ∧ Nat.Prime r ∧ N = p + q * r)
```

`PaperCount.paper` 对 `Finset.range N` 过滤，要求 `p.Prime`、`2 ≤ N-p` 及指定的因子条件。用 `primeFactorsList.length` 计入重数。中心条件为 $N\le4m\le3N$ 且 $\gcd(m,N)=1$。换元 $p\leftrightarrow N-p$ 把行计数改为素数计数。对于同一 $p$，交换 $q,r$ 或取 $q=r$ 都只计一次。

对数长度 $a,b,c,e$ 沿用论文的取值，$H=\mathfrak S(N)N/(2\log^2N)$。在 Lean 使用的积分证明中，第三层的行代价严格小于 $0.084426385$，第四层贡献为零，五层起的总量严格小于 $0.04317072$。计入支集内移后，行代价和列代价分别小于 $0.12759715$ 与 $0.06925269$。因而

$$
0.15-0.12759715-0.3\cdot0.06925269=0.001627043 .
$$

在所有充分大的偶数上保留 $0.001627$，利用 $0.001627\cdot37>0.06\ge bc$，即得中心计数大于 $H/37$。

## 解析证明与论文的对应

**从结论往回读。** `PaperCount.sharp_statement` 经 `sharp_count` 到 `signed_price`。`matrix_limits` 使用 `transfer compact_moments`。`compact_moments` 只需 `Mellin.kernelEstimates` 和 `progressions`。后者由 `Sampling.layers.progressions Boxes.uniform_verified` 得出。这些是已证明的具体定理。以下列出合成它们的主要步骤。

| 详本 | 形式证明在此处的做法 |
| --- | --- |
| 第 1–3 节 | 在实际反射对上先校准素数列，再将高层项配方。此时所有素因子重数都保留 |
| 第 4–5 节 | 在按长度标记的形状空间建立等距公式，先固定紧截断计算矩，再由全平方矩控制补集 |
| 第 6 节 | 论文保留一个可能的例外系数，并让其在 Mellin 核中衰减。Lean 在对数范围直接证明本原特征的任意固定对数次幂节省，将例外导子设为 $N+1$，它不整除任何被测模数 |
| 第 7 节 | 由加法采样界与 Gauss 和得到乘法大筛。纸面证明用对数轴上的 Fourier 展开分离乘积端点。代码用区间二分，把每个深度的系数平方和合并后套同一个采样界 |
| 第 8 节 | 以 $z=1+is$ 和 $\mathrm ds/(2\pi)$ 为反演参数。斜坡的变换为 $\exp(az)/z^2$。双约数项将短积置于模数侧，另一侧较长的支集只增加双线性和的长度 |
| 第 9–11 节 | 先投影再选切线。以三角形、四面体上的有理数不等式和可核验的二叉划分控制所有因子层 |
| 第 11–12 节 | 在相同的整数对上比较去掉第二层与去掉交叉矩符号的两种改变。固定模数上的导子分解是矩极限的另一个推论 |

素数质量用 Mathlib 的 [WeakPNT.lean](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/NumberTheory/LSeries/WeakPNT.lean) 中的 `Nat.isEquivalent_primeCounting` 和 `Chebyshev.tendsto_theta_div_atTop`。这两条定理由 Wiener–Ikehara 定理与 Dirichlet 级数的边界性质导出。本原特征标在对数范围的估计使用随库编译的 `OAI.LargePrimeGaps.siegelWalfisz`。提取范围、原始提交与许可见 [NOTICE](../NOTICE)。

**核验范围。** 形式证明覆盖存在性、定量计数、两种同参数比较与高导子下界所需的全部前提。论文第 13–15 节还对其他矩条件、有限耦合、沿正交方向的连续变化及双边约数截断作比较，这些补充命题由文中证明和相应的独立计算支撑。

## 模块阅读索引

建议从结论向前追溯。先看计数如何归结为四个矩，再沿算术估计、连续极限和数值界三条线分别核对输入。本索引第 11、12 节分别追溯两项比较和固定模导子分解。下表中的链接指向本目录下的 Lean 源码，分组按证明用途排列。

### 1. 从计数结论回到反射图

| 阅读步骤 | 源码与用途 |
| --- | --- |
| 公开结论 | [Chen.lean](SpectralChen/Chen.lean) 汇合算术极限和积分界，给出普通陈氏定理、正计数和分母 90 的下界。[PaperCount.lean](SpectralChen/PaperCount.lean) 把求和下标从余项换回素数，核对窗外补集。[SharpCount.lean](SpectralChen/SharpCount.lean) 收紧行积分上界，给出分母 74 的严格下界。 |
| 表示的含义 | [Basic.lean](SpectralChen/Basic.lean) 定义素数或两素数乘积，并展开存在性量词。[FactorCount.lean](SpectralChen/FactorCount.lean) 用含重数的素因子表证明等价条件，覆盖两个素因子相等的情形。 |
| 取样和计数 | [WaveData.lean](SpectralChen/WaveData.lean) 定义中心互素区间、反射和局部条件。[ReflectedSums.lean](SpectralChen/ReflectedSums.lean) 把总数精确分为窗内、窗外两项，证明归一化净值给出窗内计数的下界。 |
| 下界为何成立 | [Energy.lean](SpectralChen/Energy.lean) 对至少含三个素因子的行校准扣除量，把其余各层的贡献写成非负项，并分离带符号的混合项。[Arithmetic.lean](SpectralChen/Arithmetic.lean) 把整数的素因子变成对数长度，验证实际四个权函数满足局部条件。[RowMinimum.lean](SpectralChen/RowMinimum.lean) 分解代价与极小值之差，在实际波形上核验最优系数和取等条件。 |
| 权函数的构造 | [Waves.lean](SpectralChen/Waves.lean) 选定支撑范围，定义 A、B、U、V，验证一、二因子行及低层列的取值。[Differences.lean](SpectralChen/Differences.lean) 计算一至三个因子上的平移差分，为上述符号判断提供公式。 |
| 归一化和极限 | [SingularSeries.lean](SpectralChen/SingularSeries.lean) 从有限乘积构造含因子 2 的奇异级数，证明其至少为 1。[Asymptotic.lean](SpectralChen/Asymptotic.lean) 定义归一化尺度与沿偶数趋于无穷的滤子，把四个矩的极限变成逐个偶数成立的下界。 |
| 另一种矩的写法 | [RawMoments.lean](SpectralChen/RawMoments.lean) 直接用带符号混合矩和二次项重写净值，给出这组矩满足极限时的条件推论。 |

### 2. 四个矩怎样拆成可估计的量

| 阅读步骤 | 源码与用途 |
| --- | --- |
| 连接两侧 | [ProofLink.lean](SpectralChen/ProofLink.lean) 把实际形状积分及其截断极限代入算术矩。[Concrete.lean](SpectralChen/Concrete.lean) 列出所需的全体平方矩和固定截断矩，合成为四个完整极限。 |
| 解除截断 | [CompactTransfer.lean](SpectralChen/CompactTransfer.lean) 定义紧截断，并以交叉平方和控制遗漏的行、列。[Exhaustion.lean](SpectralChen/Exhaustion.lean) 从固定截断的收敛和尾界推出全和收敛。 |
| 逐项对应 | [GraphTransfer.lean](SpectralChen/GraphTransfer.lean) 把各个反射矩写成权函数配对。带符号误差对应同一行权与 UV、UU 两次配对之差，两者的极限相消。 |
| 单边展开 | [ResidueLimits.lean](SpectralChen/ResidueLimits.lean) 把配对分成主项、例外导子的倍数项和加权误差。[Progressions.lean](SpectralChen/Progressions.lean) 证明反射换位，按短模数展开配对并列出各组支撑指数。 |
| 双边展开 | [CrossedModuli.lean](SpectralChen/CrossedModuli.lean) 对长、短约数的联合计数扣除互素主项。先对长约数求和，再对短模数上的误差取绝对值。 |
| 系数从何而来 | [DivisorMoments.lean](SpectralChen/DivisorMoments.lean) 将两个约数和按最小公倍数归并，证明系数大小和支撑界。[DivisorExpansion.lean](SpectralChen/DivisorExpansion.lean) 把平移差分改写成平方自由约数上的 Möbius 和。 |

### 3. 紧截断上的算术级数估计

将每个固定截断的估计分成两部分。总质量由第 4 节计算，偏离均匀分布的误差由第 5 节控制。

| 阅读步骤 | 源码与用途 |
| --- | --- |
| 组装 | [ShapeBoxAssembly.lean](SpectralChen/ShapeBoxAssembly.lean) 把各层质量和素数乘积区间上的一致估计合并。[ShapeBox.lean](SpectralChen/ShapeBox.lean) 对素数、两个平方权、行扣除、列高层和线性权分别建立分布结论。 |
| 实际测试函数 | [ShapeBoxProfiles.lean](SpectralChen/ShapeBoxProfiles.lean) 用对数长度上的函数表示五个截断权，验证稳定性。[ShapeBoxStable.lean](SpectralChen/ShapeBoxStable.lean) 给出对称性和定量连续性的封闭规则。[ShapeBoxGain.lean](SpectralChen/ShapeBoxGain.lean) 控制非线性行校准随两个输入的变化。 |
| 从区间逼近到误差 | [ShapeBoxEstimate.lean](SpectralChen/ShapeBoxEstimate.lean) 选定误差预算，把区间族估计转移到稳定测试函数。[ShapeBoxTail.lean](SpectralChen/ShapeBoxTail.lean) 合计区间逼近余项。[ShapeBoxErrors.lean](SpectralChen/ShapeBoxErrors.lean) 把一般误差的质量及平移和转为带约数权的偏差界。 |
| 标记素因子 | [ShapeBoxMark.lean](SpectralChen/ShapeBoxMark.lean) 为每个合格行标记一个大素因子。[ShapeBoxGrid.lean](SpectralChen/ShapeBoxGrid.lean) 将该因子放入短区间并在代表点取值。[ShapeBoxFamily.lean](SpectralChen/ShapeBoxFamily.lean) 证明各片属于允许的乘积区间族，控制表示重数。 |
| 逼近的例外 | [ShapeBoxApprox.lean](SpectralChen/ShapeBoxApprox.lean) 比较原权和分片表达式，给出逐行误差。[ShapeBoxSquares.lean](SpectralChen/ShapeBoxSquares.lean) 估计含重复大素因子的例外集合大小。 |

### 4. 从素数抽样求出截断质量

| 阅读步骤 | 源码与用途 |
| --- | --- |
| 固定层到所有截断层 | [SamplingTheorem.lean](SpectralChen/SamplingTheorem.lean) 对有序抽样路径作控制收敛，得到固定层极限。[ShapeBoxExtra.lean](SpectralChen/ShapeBoxExtra.lean) 积掉辅助的末坐标。[ShapeBoxLayers.lean](SpectralChen/ShapeBoxLayers.lean) 对有限多个层求和，给出截断质量及素数层归一化。[SamplingSections.lean](SpectralChen/SamplingSections.lean) 定义上述逐层极限的离散量和连续量。 |
| 离散和的精确表示 | [SamplingValid.lean](SpectralChen/SamplingValid.lean) 验证有效路径与算术测试函数一致，给出期望恒等式。[SamplingDraw.lean](SpectralChen/SamplingDraw.lean) 递归定义抽取过程及归一化权，证明读出量可积。 |
| 逐次抽取 | [SamplingFactor.lean](SpectralChen/SamplingFactor.lean) 按首个素因子重排平方自由分解，得到递推式。[SamplingPool.lean](SpectralChen/SamplingPool.lean) 定义前缀乘积固定后的剩余分解、可选素数和归一化因子。 |
| 概率实现 | [SamplingMixture.lean](SpectralChen/SamplingMixture.lean) 将一步期望写成按素数条件化的有限混合。[SamplingQuantile.lean](SpectralChen/SamplingQuantile.lean) 用单位区间上的分位数实现有限分布，证明可测性和积分公式。 |
| 极限与控制 | [SamplingLimit.lean](SpectralChen/SamplingLimit.lean) 把各步收敛拼成整条路径的几乎处处收敛。[SamplingBound.lean](SpectralChen/SamplingBound.lean) 给出与路径和整数尺度无关的可积上界。[SamplingAE.lean](SpectralChen/SamplingAE.lean) 排除截断边界及其他零测例外。 |
| 路径的逐步收敛 | [SamplingTracks.lean](SpectralChen/SamplingTracks.lean) 在定长列表上追踪长度、总和及测试值。[SamplingStep.lean](SpectralChen/SamplingStep.lean) 由分布函数的极限得到下一步和末步的抽样极限，验证剩余尺度仍可递推。 |
| 两类素数分布 | [PrimeLaw.lean](SpectralChen/PrimeLaw.lean) 合并中间抽取与末次计数，证明末步权一致有界。[PrimeSampling.lean](SpectralChen/PrimeSampling.lean) 定义按 log p / p 加权的累积量、末次素数区间及可变尺度。 |
| 中间因子的分布 | [PrimeLawBias.lean](SpectralChen/PrimeLawBias.lean) 在变化的剩余尺度上证明累积分布收敛。[PrimeLawMertens.lean](SpectralChen/PrimeLawMertens.lean) 用分部求和和 Chebyshev 函数的素数定理估计对数权。[PrimeLawFactors.lean](SpectralChen/PrimeLawFactors.lean) 控制删去整除 N 或已选前缀的素数所损失的质量。 |
| 末因子的计数 | [PrimeLawCount.lean](SpectralChen/PrimeLawCount.lean) 用素数计数函数的渐近式计算移动区间的极限。[PrimeLawInterval.lean](SpectralChen/PrimeLawInterval.lean) 把末步区间写成两个前缀之差，并界定互素限制的误差。 |

### 5. 素数乘积区间的分布

这里的模数 q 在许多算术级数间变化。估计针对 q 的加权误差和，范围为 log q / log N < 1/2 − 10⁻¹⁶。

| 阅读步骤 | 源码与用途 |
| --- | --- |
| 结论和输入 | [BoxVerified.lean](SpectralChen/BoxVerified.lean) 代入小导子估计，得到无条件的一致界。[Box.lean](SpectralChen/Box.lean) 从小导子输入推出单个区间及区间族的估计。[BoxData.lean](SpectralChen/BoxData.lean) 定义单素数区间、乘积区间、重数上限和待估误差。 |
| 合并区间和导子 | [BoxFamily.lean](SpectralChen/BoxFamily.lean) 证明同一例外特征下各片的振幅和余项可以相加。[BoxWeights.lean](SpectralChen/BoxWeights.lean) 用粗估计和 Cauchy 不等式恢复约数权。[BoxAggregate.lean](SpectralChen/BoxAggregate.lean) 合并低、高导子区间的误差。 |
| 主项与尺度 | [BoxMain.lean](SpectralChen/BoxMain.lean) 通过特征正交提取主特征和可能的例外特征。[BoxInputs.lean](SpectralChen/BoxInputs.lean) 选取整个区间族通用的参数并控制低导子余项。[BoxScale.lean](SpectralChen/BoxScale.lean) 证明这些幂次和对数尺度最终相容。 |
| 低导子 | [BoxLow.lean](SpectralChen/BoxLow.lean) 将素数前缀的特征和界转成两类区间的估计。[BoxOmitted.lean](SpectralChen/BoxOmitted.lean) 控制由互素限制删去的非单位项。 |
| 对数范围 | [SmallVerified.lean](SpectralChen/SmallVerified.lean) 用已证的特征和估计消去小导子假设。[SmallRanges.lean](SpectralChen/SmallRanges.lean) 将范围统一到 N 的对数幂，例外槽位取 N+1。[SmallTransfer.lean](SpectralChen/SmallTransfer.lean) 把以求和端点为基准的界转成共同尺度上的带对数权估计。 |
| 小导子的解析来源 | [SmallPrimePower.lean](SpectralChen/SmallPrimePower.lean) 控制真素数幂并用分部求和去掉对数权。[CharacterLogRange.lean](SpectralChen/CharacterLogRange.lean) 证明原始 Dirichlet 特征的 Siegel–Walfisz 型估计，代码出处见项目根目录的 NOTICE。 |
| 较高导子 | [BoxHigh.lean](SpectralChen/BoxHigh.lean) 把单素数与乘积两种输入归入共同的高导子界。[BoxPrime.lean](SpectralChen/BoxPrime.lean) 由 von Mangoldt 权回到素数指示函数。[BoxVaughan.lean](SpectralChen/BoxVaughan.lean) 在限制区间上应用 Vaughan 恒等式并合计各项。 |
| 卷积各项 | [Vaughan.lean](SpectralChen/Vaughan.lean) 证明卷积分解和真素数幂误差界。[BoxShort.lean](SpectralChen/BoxShort.lean) 控制分解中的短因子。[BoxBilinear.lean](SpectralChen/BoxBilinear.lean) 对固定的模数与导子之商估计平衡的双线性项。[BoxConvolution.lean](SpectralChen/BoxConvolution.lean) 将产品区间限制写入卷积系数。 |
| 求和工具 | [BoxAbel.lean](SpectralChen/BoxAbel.lean) 在特征和的半范数下证明有限分部求和界。[BoxEnergy.lean](SpectralChen/BoxEnergy.lean) 用平方和界控制矩形及乘积窗口上的双线性特征和。 |

### 6. 双约数误差与大筛

短模数 q 仍满足上一节的限制。指数 4/5 对应内层长约数的支撑。这里使用的平均估计与第 12 节的固定模 N 特征和有不同的求和范围。

| 阅读步骤 | 源码与用途 |
| --- | --- |
| 双约数结论 | [Dispersion.lean](SpectralChen/Dispersion.lean) 合并长短约数区间，对 q 求和，得出归一化误差趋零和幂次节省。[DispersionScale.lean](SpectralChen/DispersionScale.lean) 验证短模数、长约数、约数权和对数损失满足同一组尺度条件。 |
| 导子重排 | [DispersionReindex.lean](SpectralChen/DispersionReindex.lean) 对模数除以导子所得的商重新求和，控制重复次数。[DispersionLift.lean](SpectralChen/DispersionLift.lean) 用本原特征重写联合整除计数，分离主项和余项。 |
| 导子分段 | [DispersionSmall.lean](SpectralChen/DispersionSmall.lean) 由区间特征和估计控制低导子并汇合各段。[DispersionHigh.lean](SpectralChen/DispersionHigh.lean) 在固定商下估计高导子。[DispersionSaving.lean](SpectralChen/DispersionSaving.lean) 在平衡范围内从大筛界提取幂次节省。 |
| 变端点 | [DispersionProduct.lean](SpectralChen/DispersionProduct.lean) 由矩形界推出乘积区间的大筛估计。[DispersionPrefix.lean](SpectralChen/DispersionPrefix.lean) 用二分法把随另一变量移动的前缀端点分离。 |
| 互素主项 | [UnitProgression.lean](SpectralChen/UnitProgression.lean) 估计联合整除的主项及其误差。[ShiftInterval.lean](SpectralChen/ShiftInterval.lean) 用平移区间和中国剩余定理计算未加互素限制的计数。[UnitInterval.lean](SpectralChen/UnitInterval.lean) 以 Möbius 反演估计互素区间长度。 |
| 乘法大筛 | [LargeSieveBilinear.lean](SpectralChen/LargeSieveBilinear.lean) 将本原特征上的平方和界用于按二次幂分段的双线性和。[LargeSieveMultiplicative.lean](SpectralChen/LargeSieveMultiplicative.lean) 由既约分数的间距推出乘法大筛。 |
| 加法正交 | [LargeSieveCharacters.lean](SpectralChen/LargeSieveCharacters.lean) 用 Gauss 和及 Parseval 恒等式将本原特征和转成加法取样。[LargeSieve.lean](SpectralChen/LargeSieve.lean) 由三角多项式及其导数的平方积分控制分离点上的取样和。 |
| 诱导特征 | [CharacterConductor.lean](SpectralChen/CharacterConductor.lean) 按原始导子重排特征并记录互素条件。[CharacterInterval.lean](SpectralChen/CharacterInterval.lean) 用几何级数估计本原特征的区间和。[CharacterInduced.lean](SpectralChen/CharacterInduced.lean) 处理提升到较大模数后增加的互素限制。 |
| 约数分块工具 | [DivisorTotient.lean](SpectralChen/DivisorTotient.lean) 控制欧拉函数倒数的和以及互补约数分块的代价。[DivisorBlock.lean](SpectralChen/DivisorBlock.lean) 同时按导子和模数分块，给出矩形矩界。[DivisorDyadic.lean](SpectralChen/DivisorDyadic.lean) 将分块正交界推广到变动区间。 |
| 约数正交与奇偶恒等式 | [DivisorParseval.lean](SpectralChen/DivisorParseval.lean) 在另一约数变量上建立 Parseval 界及其按导子分组的形式。[Liouville.lean](SpectralChen/Liouville.lean) 给出 Liouville 函数、截断 Möbius 因子与诱导特征和的辅助恒等式。 |

### 7. Mellin 核与极限常数

先核对四类积分与算术和的等式，再检查极限交换和留数计算。单坐标均值、算术级数主项、限制在导子倍数上的项和双约数主项分别记为 I₀、I₁、IStar、I₂。

| 阅读步骤 | 源码与用途 |
| --- | --- |
| 总入口 | [MellinBridge.lean](SpectralChen/MellinBridge.lean) 对应四类归一化算术核与积分，汇成 kernelEstimates 和 singleKernels。[MellinIntegrals.lean](SpectralChen/MellinIntegrals.lean) 给出四类积分的定义和相位的模长。 |
| 积分回到算术和 | [MellinEval.lean](SpectralChen/MellinEval.lean) 核对 I₀、I₁、IStar 的单组约数展开。[MellinDouble.lean](SpectralChen/MellinDouble.lean) 验证 I₂ 的双组互素约数展开。[MellinFinite.lean](SpectralChen/MellinFinite.lean) 对有限约数集上的任意权逐项积分。[MellinCoefficient.lean](SpectralChen/MellinCoefficient.lean) 用反演提取最小公倍数系数。 |
| 有限乘积到无限乘积 | [MellinExpansion.lean](SpectralChen/MellinExpansion.lean) 精确展开有限个素数上的 Euler 乘积。[MellinExhaust.lean](SpectralChen/MellinExhaust.lean) 用有限素数集穷尽允许的平方自由约数。[MellinNet.lean](SpectralChen/MellinNet.lean) 在固定 N 下控制截断核并取极限。 |
| 实际权函数 | [MellinProfiles.lean](SpectralChen/MellinProfiles.lean) 构造四个变换，计算所需的六个内积。[MellinDecay.lean](SpectralChen/MellinDecay.lean) 给出它们在竖直线上的二次衰减。[MellinPair.lean](SpectralChen/MellinPair.lean) 把极限双线性型归结为线性、二次截断函数的配对。 |
| 反演与内积 | [MellinGram.lean](SpectralChen/MellinGram.lean) 计算两类截断函数的 Gram 矩阵。[MellinCurve.lean](SpectralChen/MellinCurve.lean) 通过积分线性端点得到二次函数的反演式。[MellinInverse.lean](SpectralChen/MellinInverse.lean) 证明线性截断函数的逆变换。[MellinHalf.lean](SpectralChen/MellinHalf.lean) 计算所需的半轴 Fourier 变换和可积性。 |
| 交换极限 | [MellinConvergence.lean](SpectralChen/MellinConvergence.lean) 证明单组频率及导子倍数限制下的积分极限。[MellinFour.lean](SpectralChen/MellinFour.lean) 计算四频率极限。[MellinDominated.lean](SpectralChen/MellinDominated.lean) 对二重、四重积分应用控制收敛并分解极限积分。 |
| 可积控制 | [MellinMeasurable.lean](SpectralChen/MellinMeasurable.lean) 验证 Euler 核与频率权可测。[MellinMajorant.lean](SpectralChen/MellinMajorant.lean) 构造容纳对数损失的可积上界。[MellinWeighted.lean](SpectralChen/MellinWeighted.lean) 在保留留数因子的情况下控制配对权和强制局部因子的增长。 |
| 逐点极限 | [MellinLimit.lean](SpectralChen/MellinLimit.lean) 证明一组和两组频率主核的逐点极限。[MellinMean.lean](SpectralChen/MellinMean.lean) 单独处理分母为 p 的单坐标均值。[MellinForced.lean](SpectralChen/MellinForced.lean) 证明强制包含给定导子的局部乘积随导子增大而消失。 |
| 剥离主因子 | [MellinRaw.lean](SpectralChen/MellinRaw.lean) 分解原始 Euler 核。[MellinNormalize.lean](SpectralChen/MellinNormalize.lean) 逐素数消去 ζ 商并识别基准因子。[MellinSeries.lean](SpectralChen/MellinSeries.lean) 把奇异级数写成与局部计算一致的素数乘积。 |
| 留数乘积 | [MellinKernel.lean](SpectralChen/MellinKernel.lean) 由局部误差和尾部控制证明归一化留数乘积收敛。[MellinLocal.lean](SpectralChen/MellinLocal.lean) 给出各类局部因子的分母下界和偏离主项的估计。 |
| 随 N 变化的素因子 | [MellinDivisors.lean](SpectralChen/MellinDivisors.lean) 估计整除变化模数 N 的素数造成的误差。[MellinGrowth.lean](SpectralChen/MellinGrowth.lean) 在各条竖直线上吸收删去这些素数的损失。[MellinMertens.lean](SpectralChen/MellinMertens.lean) 控制素数倒数和。 |
| 全频率范围 | [MellinVertical.lean](SpectralChen/MellinVertical.lean) 合并整条竖直线上的留数估计。[MellinRatio.lean](SpectralChen/MellinRatio.lean) 控制完整 ζ 商。[MellinPole.lean](SpectralChen/MellinPole.lean) 计算双变量 ζ 商在极点附近的极限。[MellinPhase.lean](SpectralChen/MellinPhase.lean) 将平移相位与 ζ 函数的 Euler 乘积对应。 |
| ζ 函数的解析界 | [MellinStrip.lean](SpectralChen/MellinStrip.lean) 在紧带上控制消去极点后的函数及其倒数。[MellinHigh.lean](SpectralChen/MellinHigh.lean) 给出远离极点时的倒数界。[MellinShift.lean](SpectralChen/MellinShift.lean) 估计高频下短距离水平平移的变化。[MellinTruncate.lean](SpectralChen/MellinTruncate.lean) 从绝对收敛半平面内的截断和得到误差界。 |

### 8. 连续形状空间、等距性与分层

下文以素因子个数称呼各层。抽样深度 n 只记录主动抽取的次数，算上最后的剩余长度，共有 n+1 个因子。

| 阅读步骤 | 源码与用途 |
| --- | --- |
| 从截断到全空间 | [IsometryCutoff.lean](SpectralChen/IsometryCutoff.lean) 证明紧集几乎处处穷尽形状空间，识别行列积分。[IsometryProfile.lean](SpectralChen/IsometryProfile.lean) 验证四个实际权的平方可积性，计算范数与配对常数。[Regularity.lean](SpectralChen/Regularity.lean) 将行扣除的两个乘子延拓到零点，给出连续性和可积性。 |
| 去除次序 | [IsometrySymmetry.lean](SpectralChen/IsometrySymmetry.lean) 对有序标记作对称化，得到无序形状上的积分。[IsometrySimplex.lean](SpectralChen/IsometrySimplex.lean) 证明单纯形积分在相邻交换下不变，并计算均匀矩。 |
| 核心等距关系 | [IsometryCore.lean](SpectralChen/IsometryCore.lean) 按首个标记递推，证明观测变换保范数和内积。[IsometryMarks.lean](SpectralChen/IsometryMarks.lean) 定义有序抽样的测度、停止规则和带剩余长度权的观测。 |
| 从多项式推广 | [IsometryDensity.lean](SpectralChen/IsometryDensity.lean) 由多项式稠密性延拓保范数、保内积关系。[IsometryVariance.lean](SpectralChen/IsometryVariance.lean) 建立剩余长度区间上的方差恒等式与递推式在多项式上的唯一性。 |
| 行列分层 | [IsometryFour.lean](SpectralChen/IsometryFour.lean) 证明四因子层的行扣除为零，给出行积分分解和从总平方范数扣除前三层的列积分公式。[IsometryHigh.lean](SpectralChen/IsometryHigh.lean) 固定前三个标记，把至少五个因子时的行扣除上界降为三维积分。 |
| 剩余因子的奇偶性 | [Isometry.lean](SpectralChen/Isometry.lean) 计算固定三个标记后的条件内积。[IsometryReflection.lean](SpectralChen/IsometryReflection.lean) 用反射把剩余部分投影到奇、偶两类。[Tangent.lean](SpectralChen/Tangent.lean) 为两类贡献构造可取有理参数的支撑直线。 |

### 9. 行列积分的端点界和三角形求积

端点计算先在未内移的权函数上进行，再计入支撑内移的误差。检查最终数值时以实际调用的证书为准。有理数网格的高层界作为 `Table` 的参数出现。主定理直接调用 `high_sharp` 所验证的二叉划分界。

| 阅读步骤 | 源码与用途 |
| --- | --- |
| 证书汇总 | [EndpointCertified.lean](SpectralChen/EndpointCertified.lean) 将四面体证书换算为高层上界 0.04317072，给出行总界和普通表示定理所需的推论。[EndpointBounds.lean](SpectralChen/EndpointBounds.lean) 定义分层量并证明从各层界到总积分界的条件推论。 |
| 支撑内移 | [EndpointProfiles.lean](SpectralChen/EndpointProfiles.lean) 把未内移的行列权、积分区域和位移误差具体化。[Budget.lean](SpectralChen/Budget.lean) 从二阶矩估计推出积分变化界。[Perturbation.lean](SpectralChen/Perturbation.lean) 给出行扣除和列平方对参数扰动的逐点界。 |
| 行的三因子层 | [EndpointRow.lean](SpectralChen/EndpointRow.lean) 汇总一百个三角形上的证书，得到第三层上界 0.084426385。[CubatureUpperWitness.lean](SpectralChen/CubatureUpperWitness.lean) 提供逐格三次多项式系数并核对总和。[CubatureCubic.lean](SpectralChen/CubatureCubic.lean) 证明通过检验的多项式给出单格积分上界。 |
| 行的多项式检验 | [CubatureForms.lean](SpectralChen/CubatureForms.lean) 定义齐次形式、三次多项式及检验条件。[CubatureFormEval.lean](SpectralChen/CubatureFormEval.lean) 从系数非负推出整个单元上的不等式。[CubatureLinear.lean](SpectralChen/CubatureLinear.lean) 验证十等分网格内实际权函数的仿射表达。[EndpointQuartic.lean](SpectralChen/EndpointQuartic.lean) 给出行扣除的全局四次上界。 |
| 列的低层 | [EndpointColumn.lean](SpectralChen/EndpointColumn.lean) 从总平方范数扣除前三层并计入内移误差，得到列上界 0.06925269。[EndpointPair.lean](SpectralChen/EndpointPair.lean) 分段计算二因子层。[EndpointTriple.lean](SpectralChen/EndpointTriple.lean) 汇总三因子层各格下界。 |
| 列的整数证书 | [CubatureWitness.lean](SpectralChen/CubatureWitness.lean) 提供二十等分网格上四百个三角形的二次下界见证。[CubatureScore.lean](SpectralChen/CubatureScore.lean) 用整数计算节点及单元分值。[CubatureScale.lean](SpectralChen/CubatureScale.lean) 证明整数分值与实数求积值的缩放关系。 |
| 列的局部下界 | [CubatureDual.lean](SpectralChen/CubatureDual.lean) 证明三因子列被积函数的逐点下界。[CubatureModel.lean](SpectralChen/CubatureModel.lean) 将下界写成网格坐标上的多项式。[CubatureRule.lean](SpectralChen/CubatureRule.lean) 用单项式矩验证三角形上至七次的有理求积公式。 |
| 三角形的积分工具 | [CubatureLower.lean](SpectralChen/CubatureLower.lean) 用加权平方不等式建立列的局部下界。[CubatureLowMesh.lean](SpectralChen/CubatureLowMesh.lean) 将无序层积分转成网格积分。[CubatureGrid.lean](SpectralChen/CubatureGrid.lean) 证明标准直角三角形的剖分及面积缩放。[CubatureTriangle.lean](SpectralChen/CubatureTriangle.lean) 计算三次矩和插值型上界。 |
| 单纯形矩 | [CubatureMoments.lean](SpectralChen/CubatureMoments.lean) 由单项式公式得到均匀单纯形及四面体上的矩。[CubatureSimplex.lean](SpectralChen/CubatureSimplex.lean) 用逐坐标积分和 Beta 积分计算幂乘积的积分。 |

### 10. 五因子及以上的四面体证书

先看覆盖与求和的正确性，再抽查单个叶节点的局部估计。整棵树的整数数据保存在源码中。

| 阅读步骤 | 源码与用途 |
| --- | --- |
| 树证书 | [CubatureTreeWitness.lean](SpectralChen/CubatureTreeWitness.lean) 给出分离平面、叶节点数据和分块检验结果。[CubatureSound.lean](SpectralChen/CubatureSound.lean) 把有效树的体积及总分转成整个积分的上界。[CubatureTree.lean](SpectralChen/CubatureTree.lean) 定义分支、叶节点、有效性检验和子树合并。 |
| 积分区域 | [EndpointHigh.lean](SpectralChen/EndpointHigh.lean) 将未内移的高层代价化为三标记积分。[CubatureSort.lean](SpectralChen/CubatureSort.lean) 按长度排序，把六个排列归到同一有序区域。[CubatureDensity.lean](SpectralChen/CubatureDensity.lean) 处理六种次序带来的密度项。 |
| 覆盖和体积 | [CubaturePacking.lean](SpectralChen/CubaturePacking.lean) 用行列式和分离平面控制各叶区域的体积与重叠。[CubatureVolume.lean](SpectralChen/CubatureVolume.lean) 证明三维仿射换元的测度归一化。[CubatureMesh.lean](SpectralChen/CubatureMesh.lean) 给出已知覆盖和各单元上界时的求和公式。 |
| 叶节点 | [CubatureLeaf.lean](SpectralChen/CubatureLeaf.lean) 将整数检验结果转成单个四面体的实数代价上界。[CubatureChecks.lean](SpectralChen/CubatureChecks.lean) 定义顶点读数、偶奇分量和向上取整的整数运算。[CubatureInteger.lean](SpectralChen/CubatureInteger.lean) 把整数坐标、平面和区域条件还原到实数空间。 |
| 分片仿射性 | [CubatureSlabs.lean](SpectralChen/CubatureSlabs.lean) 证明十三类平面方向足以检验各个截断分支。[CubatureAffinity.lean](SpectralChen/CubatureAffinity.lean) 从顶点比较推出单元内所需数据的仿射性。[CubatureReading.lean](SpectralChen/CubatureReading.lean) 核对各顶点的质量、内积和反射内积。 |
| 带权重心 | [CubatureRounding.lean](SpectralChen/CubatureRounding.lean) 对六个倒数乘积分别作向上取整。[CubatureBalance.lean](SpectralChen/CubatureBalance.lean) 从整数加权重心恢复 Gram 矩阵。[CubatureTangent.lean](SpectralChen/CubatureTangent.lean) 把有理切线参数转成支撑函数上界。 |
| 实数局部估计 | [CubatureMatrix.lean](SpectralChen/CubatureMatrix.lean) 把矩阵数据和支撑平面组合成四面体上的积分界。[CubatureZero.lean](SpectralChen/CubatureZero.lean) 单独处理对角项为零时的退化情形。[CubatureWeighted.lean](SpectralChen/CubatureWeighted.lean) 用单纯形矩积分带权支撑平面。[Cubature.lean](SpectralChen/Cubature.lean) 证明顶点插值和奇偶投影所需的矩阵不等式。 |

### 11. 同一批反射对上的两项比较

两项比较分别考察只准素数作余项、逐项取绝对值的影响。所得负值只说明相应下界失去正性。

| 阅读步骤 | 源码与用途 |
| --- | --- |
| 比较入口 | [Comparison.lean](SpectralChen/Comparison.lean) 在同一归一化下合并两项结论。第一项改变允许的素因子个数，第二项保持行列预算不变。 |
| 第二个素因子 | [TwoFactorCredit.lean](SpectralChen/TwoFactorCredit.lean) 将扣除起点从三个因子提前到两个，证明差额恒等式，并验证改动后的量确为素数对的下界。[TwoFactorCreditLimits.lean](SpectralChen/TwoFactorCreditLimits.lean) 把恰含两个因子的行分为扣除项与带符号误差，分别取极限。 |
| 两因子积分 | [TwoFactorCreditShape.lean](SpectralChen/TwoFactorCreditShape.lean) 证明两因子层的连续扣除量至少为 0.31。[TwoFactorIntegral.lean](SpectralChen/TwoFactorIntegral.lean) 以较小的因子长度为变量，给出对称二因子积分的一维公式。 |
| 逐项绝对值 | [AbsoluteGraph.lean](SpectralChen/AbsoluteGraph.lean) 证明绝对值均值最终超过 0.001646，并分别给出正负两部分的下界。[AbsoluteLocal.lean](SpectralChen/AbsoluteLocal.lean) 以截断权建立逐点比较。[AbsoluteMix.lean](SpectralChen/AbsoluteMix.lean) 求出辅助平方权与列权配对的 Mellin 极限。 |
| 辅助测试函数 | [AbsoluteProfile.lean](SpectralChen/AbsoluteProfile.lean) 定义辅助权 D 及列上的二次式 Q、截断式 R 和差 J。[AbsoluteClip.lean](SpectralChen/AbsoluteClip.lean) 证明截断式的上界及差的非负性。[AbsoluteTests.lean](SpectralChen/AbsoluteTests.lean) 定义行测试及未内移的行列测试。[AbsoluteCap.lean](SpectralChen/AbsoluteCap.lean) 研究行测试的二次上界与连续延拓。 |
| 稳定性与积分 | [AbsoluteStable.lean](SpectralChen/AbsoluteStable.lean) 验证实际截断测试所需的稳定性、可积性。[AbsoluteRegular.lean](SpectralChen/AbsoluteRegular.lean) 证明端点测试对称、非负且可积。[AbsoluteShift.lean](SpectralChen/AbsoluteShift.lean) 估计支撑内移引起的变化。[AbsoluteMass.lean](SpectralChen/AbsoluteMass.lean) 将各层下界和位移误差合并为实际测试积分的下界。 |
| 二、三因子层 | [AbsolutePair.lean](SpectralChen/AbsolutePair.lean) 按区间拼合二因子列积分下界。[AbsolutePairValues.lean](SpectralChen/AbsolutePairValues.lean) 提供分段原函数与有理数估计。[AbsoluteMeshTriple.lean](SpectralChen/AbsoluteMeshTriple.lean) 汇总三因子行列的网格证书。[AbsoluteMeshGrid.lean](SpectralChen/AbsoluteMeshGrid.lean) 统一三角形坐标和积分归一化。 |
| 行的局部下界 | [AbsoluteMeshRow.lean](SpectralChen/AbsoluteMeshRow.lean) 用单元平均及三个长度乘积的积分证明局部下界。[AbsoluteMeshAffine.lean](SpectralChen/AbsoluteMeshAffine.lean) 核对各行量的仿射插值。[AbsoluteMeshPhi.lean](SpectralChen/AbsoluteMeshPhi.lean) 从两项多项式约束推出行测试。[AbsoluteMeshCone.lean](SpectralChen/AbsoluteMeshCone.lean) 证明这些约束在凸组合下保持可行。 |
| 行的整数检验 | [AbsoluteMeshRowScore.lean](SpectralChen/AbsoluteMeshRowScore.lean) 构造整数见证并检验逐格得分。[AbsoluteMeshRowLines.lean](SpectralChen/AbsoluteMeshRowLines.lean) 逐行核算网格和。[AbsoluteMeshRowCheck.lean](SpectralChen/AbsoluteMeshRowCheck.lean) 合并各行，验证行测试总分。 |
| 列的局部下界 | [AbsoluteMeshColumn.lean](SpectralChen/AbsoluteMeshColumn.lean) 将倒数密度的仿射下界用于列积分。[AbsoluteMeshPoly.lean](SpectralChen/AbsoluteMeshPoly.lean) 表示单元上的多项式。[AbsoluteMeshScale.lean](SpectralChen/AbsoluteMeshScale.lean) 将实数求积节点的读数换算为整数。 |
| 列的整数检验 | [AbsoluteMeshScore.lean](SpectralChen/AbsoluteMeshScore.lean) 在六十等分网格上计算各格的整数分值。[AbsoluteMeshColumnLines.lean](SpectralChen/AbsoluteMeshColumnLines.lean) 逐行核算列测试。[AbsoluteMeshColumnCheck.lean](SpectralChen/AbsoluteMeshColumnCheck.lean) 验证列测试总分。 |

### 12. 固定模 N 的带符号特征和

这一分支从已经得到的全体矩极限出发。它把总量中的主特征和中间导子贡献分离出来，进而确定高导子部分的符号。

| 阅读步骤 | 源码与用途 |
| --- | --- |
| 高导子结论 | [HighConductors.lean](SpectralChen/HighConductors.lean) 合并总量极限、主特征比例和中间导子界，证明高导子带符号和归一化后的实部最终超过 1/6000。[FixedFamilies.lean](SpectralChen/FixedFamilies.lean) 识别 N = 2ℓ 和 N = 2ℓ²（ℓ 为奇素数）时各个导子块，计算素数幂族的主项比例。 |
| 精确分解 | [PrincipalCharacter.lean](SpectralChen/PrincipalCharacter.lean) 将带符号总量分为主特征、中间导子和高导子三段。[FixedReflection.lean](SpectralChen/FixedReflection.lean) 以模 N 的乘法特征正交表示反射配对，保留反射产生的 χ(−1)。[ConductorRatio.lean](SpectralChen/ConductorRatio.lean) 证明主特征的归一化系数至多为 8/9。 |
| 主特征 | [SingleMeans.lean](SpectralChen/SingleMeans.lean) 求出主特征涉及的各个单坐标均值和组合极限。[SingleModulus.lean](SpectralChen/SingleModulus.lean) 将单个权函数在中心互素区间的均值转为单坐标约数核。 |
| 中间导子 | [IntermediateConductors.lean](SpectralChen/IntermediateConductors.lean) 将短约数权的二阶矩界与另一侧的 Parseval 界结合，处理四个实际张量。[FixedLow.lean](SpectralChen/FixedLow.lean) 平衡网格大小和端点移动代价，给出中间导子二阶矩的幂次节省。 |
| 分块与移动 | [FixedCells.lean](SpectralChen/FixedCells.lean) 对分离后的单元和中间导子求和。[FixedWindow.lean](SpectralChen/FixedWindow.lean) 在固定端点分离约数与区间变量。[FixedShift.lean](SpectralChen/FixedShift.lean) 估计移动端点造成的平方误差。[FixedMesh.lean](SpectralChen/FixedMesh.lean) 划分短约数范围并界定受移动影响的边界点。 |
| 固定导子的矩 | [FixedParseval.lean](SpectralChen/FixedParseval.lean) 在一套剩余类代表的子集上证明 Parseval 恒等式。[FixedPair.lean](SpectralChen/FixedPair.lean) 对同一本原特征下的约数多项式与区间和应用 Cauchy 不等式。[FixedSubpower.lean](SpectralChen/FixedSubpower.lean) 把两个四阶矩中的对数损失吸收到任意小的正幂中。 |
| 区间四阶矩 | [FixedInterval.lean](SpectralChen/FixedInterval.lean) 合并长、短区间及互素限制，得到本原特征区间和的四阶矩界。[FixedFrequency.lean](SpectralChen/FixedFrequency.lean) 将正负频率分开并处理偶模数的中点。[FixedDyadic.lean](SpectralChen/FixedDyadic.lean) 按二次幂分组估计几何级数系数的四阶矩。 |
| 多项式四阶矩 | [FixedPolynomial.lean](SpectralChen/FixedPolynomial.lean) 把特征多项式平方，在固定模数上用正交性控制四阶矩。[FixedDivisors.lean](SpectralChen/FixedDivisors.lean) 给出平方卷积系数所需的约数矩及其调和加权和的界。 |
