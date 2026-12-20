# 广义黎曼猜想下全体偶数陈氏表示的预解式与特征谱

**Zhe Wei** · [English](README.md) · [中文简本](paper/concise-zh.pdf) · [中文详本](paper/characters-zh.pdf) · [英文简本](paper/concise.pdf) · [英文详本](paper/characters.pdf)

**定理。** 假设黎曼 $\zeta$ 函数满足黎曼猜想，且所有本原非主 Dirichlet 特征的 $L$ 函数满足广义黎曼猜想。则对**每个偶数 $N\ge4$**，至少存在下列两类表示中的一种

$$
N=p+q \qquad\text{或}\qquad N=p+qr ,
$$

其中 $p,q,r$ 为素数，允许 $q=r$。用 $\Omega$ 按重数计素因子，记 $R_j(N)$ 为满足 $p<N$、$N-p\ge2$、$\Omega(N-p)=j$ 的素数 $p$ 的个数。本文证明 $R_1(N)+R_2(N)\ge1$。

[**Lean 定理原文**](Proof/Second/Statement.lean) · [全区间合成](Proof/Second/AllEvenGRH.lean) · [论文公式与 Lean 对照](verification/equations.md) · [证明导读](PROOF_MAP.md) · [复核方法](VERIFICATION.md) · [重放日志](verification/replay.txt)

## 摘要

固定 $N$。用 $m=N-p$ 的真实素因子构造以因子对为坐标的向量，借助预解式的相对迹，把向量的平方范数变成带符号的响应。两类合法的双素因子构型保留正响应，且无须扣除三因子项。允许第二个素因子的作用在这条算子比较中体现。

在原素数样本上，用张量 Fourier 展开及系数收缩控制平均响应。对反射方程 $p+qrs=N$，在**实际模数**的完整单位群上用 Gram 矩阵度量相关性，再用**本原导子**估计长素数和。Mellin 变换、临界线上的零点估计和有向舍入的整数证书在同一个 $N$ 上给出严格正余量。小端用二进制平移证书覆盖，最后一段用一致估计覆盖整个半轴。

## 形式化核验

| 对象 | 核验结果 |
|---|---|
| 项目源代码 | 1,177 个 Lean 模块，共 233,508 行 |
| 唯一根节点 [`Second.all_even_chen`](Proof/Second/Statement.lean) | 内核闭包含 153,339 个声明，其中 119,406 个定理 |
| 证明项与定义体 | 沿此类依赖可达 152,455 个声明，附 [86 条代表路径](verification/main-summary.json) |
| 全部核验入口 | **空环境内核重放通过**，21 个入口的联合闭包共 153,710 个声明 |
| 公理 | `propext`、`Classical.choice`、`Quot.sound` |

两条临界线假设均在主定理中显式量化。证明所需的有限计算全部随附。[公式索引](verification/equations.md) 列出四稿的编号和页码，并链接到 TeX 及 Lean 源码行，区分主证明的实际依赖与单独核验的配套结论。

## 哪两处谱估计改变了符号

记 $L=\log N$。下表在同一区间、同一归一化下保留其他所有估计，只改变所指的一项。数值为两条充分不等式各自的余量。

| $L$ 的范围 | 正文所用的界 | 削弱该项以后 |
|---|---:|---:|
| $[14.0625,14.125)$ | $+0.002404998$ | 模 $105$ 的各块在带符号合并前逐块取绝对值，余量 $\le-0.0048531013$ |
| $[122.25,122.5)$ | $>0.000418$ | 张量演化最后一段的衰减因子改为一，余量 $<-0.000200$ |

[模 105 的对照](Proof/Second/Early/LowAblation.lean) 核实了这组参数属于实际使用的单元。[张量收缩的对照](Proof/Second/Sensitivity.lean) 保留同一项反射上界。二者分别量出这份证明中一项谱信息对最后比较的影响。

## 全区间如何衔接

| 范围 | 论证 | 入口 |
|---|---|---|
| $4\le N,\ L<14$ | 二进制素数平移，连续核验至 $1\,210\,000$ | [有限证书](Proof/Chen/Finite/BinaryQuant.lean) |
| $14\le L<56$ | 三组有交叠的单元，有限 Fourier 带符号和及配对特征估计 | [小段](verification/early.md) |
| $56\le L<4600$ | 有限张量演化、反射 Gram 矩阵和逐区间整数比较 | [普通样本](verification/flow.md) · [反射样本](verification/frames.md) |
| $4600\le L$ | 一致张量界、三频谐波估计与两种长窗估计 | [无限区间](Proof/Second/Flow/InfiniteAssembly.lean) |

[模数核验](verification/level.md) 分别追踪原样本与反射样本的等差进程。全篇没有使用分布水平超过 $1/2$ 的定理。

## 复现顺序

在当前目录使用 Lean 4.36.0、锁定版本的 Mathlib 和 Python 3.11 或更高版本。

```sh
lake exe cache get
lake env python -B scripts/replay.py --plan
lake env python -B scripts/replay.py --kernel --jobs 2
```

省略 `--jobs 2` 可使用默认的单进程编译。已有 Mathlib 构建、独立运行、单根依赖检查与内核重放的步骤见[核验说明](VERIFICATION.md)。

## 文件导航

- [`paper/`](paper/) 收录中英详简四稿的 PDF 和 TeX。[编译说明](paper/README.md) 列出四个入口文件。
- [`Proof/Second/`](Proof/Second/) 包含谱算子、实际算术估计和主定理合成。[`Proof/`](Proof/) 其余目录提供解析引理、精确计数、有限算术和小端证书。
- [`scripts/`](scripts/) 提供按依赖编译、检查依赖表和空环境重放的程序。[`lean-toolchain`](lean-toolchain)、[`lakefile.toml`](lakefile.toml)、[`lake-manifest.json`](lake-manifest.json) 锁定环境。
- [`verification/`](verification/) 包含公式索引、逐声明依赖、源文件摘要和重放记录。[`PROOF_MAP.md`](PROOF_MAP.md) 从表示数反向追踪证明。
- [`RESEARCH.md`](RESEARCH.md) 说明证明构造的演进与不同层次的谱方法。
- [`third-party/`](third-party/ATTRIBUTION.md) 说明随附的九个外部模块的来源及原作者。[`CHECKSUMS.sha256`](CHECKSUMS.sha256) 覆盖其余所有发布文件。

[引用信息](CITATION.cff) · [Apache 2.0 许可](LICENSE) · [版权声明](NOTICE)
