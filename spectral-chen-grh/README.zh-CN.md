# 广义黎曼假设下的特征谱与全偶数陈氏表示

**Zhe Wei** · [English](README.md) · [中文论文](paper/characters-zh.pdf) · [英文论文](paper/characters.pdf) · [Lean 主定理](Proof/AllEvenGRH.lean) · [证明索引](PROOF_MAP.md)

## 摘要

在狄利克雷 $L$ 函数的广义黎曼假设下，对每个偶数 $N\ge4$，我们证明有超过 $N/(1000\log^2N)$ 个素数 $p$，使 $N-p$ 为素数或两个不同素数的乘积。当 $\log N\ge4600$ 时，分母可改为 $20\log^2N$。这就保证了每个偶数 $N\ge4$ 至少有一个陈氏表示。

关键的谱估计处理固定 $N$ 上的反射关系 $p=N-qrs$。在梅林变换的临界线上，两个长窗素数和给出同一特征乘子的平方。对短窗素数和，先在**原模数**的单位群上扣除常数分量，用特征正交性计算落在同一单位类的素数对。对两个长窗素数和，则降到本原导子，利用零点谱估计。最后通过整除条件上的带符号比较，将这些界传回陈氏加权计数。

## 定理与假设

令 $L=\log N$。以 $R_j(N)$ 记满足 $p<N$、$N-p\ge2$ 及 $\Omega(N-p)=j$ 的素数 $p$ 的个数，素因子按重数计。以 $R_*(N)$ 记使 $N-p$ 为素数或可写成 $qr$ 的首素数个数，其中 $q<r$ 都是素数。每个首素数只计一次。[定量定理](Proof/AllEvenGRH.lean) 给出

$$
R_1(N)+R_2(N)\ \ge\ R_*(N)\ >\ \frac{N}{1000L^2}.
$$

[计数恒等式](Proof/Chen/Count/OmegaCount.lean) 把素数平方逐项加回。因此，$N=p+q$ 或 $N=p+qr$，后一种表示允许 $q=r$。若一个偶数没有二元哥德巴赫表示，上述下界全部由两个不同素因子的乘积给出，见 [`if_no_binary`](Proof/CheckCounts.lean)。

[零点假设](Proof/Chen/GRH/CriticalStrip.lean) 要求 $\zeta$ 及所有本原非主狄利克雷特征的 $L$ 函数在开临界带内的零点实部均为 $1/2$。Lean 定理 `SignedReflection.chen_statement` 把这两项假设直接列为参数，核验的命题是从 GRH 到全偶数陈氏表示的蕴含。

## 谱估计如何进入下界

[逐点比较](Proof/SpectralChen/Count/GlobalRows.lean) 保留合法半素数的贡献。在所取样本内，两个不同素因子都大于标记区间的上端时保留整行，只有一个落入标记区间时保留半行。这样，第一个需要反射扣除的平方自由乘积含有三个素因子。两个长因子用于构造乘子的平方，余下的短因子可以取特征二阶矩。

固定模 $d$ 的单位类 $c$。将短窗系数按单位类汇集为向量 $H_d$，令 $C_\tau$ 是一个长窗给出的卷积算子，$\Pi$ 是到常数子空间的正交投影。高度 $\tau$ 处的反射偏差对应矩阵元

$$
\left\langle C_\tau^2(I-\Pi)H_d,(I-\Pi)\delta_c\right\rangle
=\frac{1}{\varphi(d)}\sum_{\chi\ne\chi_0}\overline{\chi(c)}P_\chi R_\chi^2 .
$$

[帕塞瓦尔恒等式](Proof/SpectralChen/Characters/GlobalCharacterPlancherel.lean) 消去不同单位类之间的交叉项。[固定模数估计](Proof/SpectralChen/Characters/GlobalCharacterMellin.lean) 先保留非主特征的精确能量，再用同余间距给出统一上界。[梅林积分](Proof/SpectralChen/Reflection/GlobalOrderedBound.lean) 将它变成反射计数的误差界。论文第 10 节在其余参数不变时，计算了在每个短窗和内部先取绝对值会损失多少。

## 核验顺序

使用 [Lean 4.36.0](lean-toolchain)、Git 和 Python 3.10 或更高版本。[Lake 清单](lake-manifest.json) 固定 Mathlib 和各依赖的版本。安装 Elan 后在仓库根目录依次执行

```sh
lake exe cache get
lake env python -B scripts/replay.py --plan
lake env python -B scripts/replay.py --kernel
```

若本机的 Python 命令为 `python3`，相应替换即可。第一步取得依赖及 Mathlib 缓存。第二步检查九份外部源码的摘要及导入关系。第三步按依赖顺序编译，检查九条定理的公理与传递依赖，并从空环境开始用 Lean 内核重放。成功时末行以 `Kernel replay from empty environment passed` 开头。[核验说明](PROOF_MAP.md#verification) 列出局部检查、离线构建及公理审计的方法。

## 文件导航

| 路径 | 内容 |
| --- | --- |
| [中文主文件](paper/characters-zh.tex) · [英文主文件](paper/characters.tex) | [中文分章](paper/zh/)、[英文分章](paper/en/)、共用[版式](paper/layout.tex)与[参考文献](paper/references.tex) |
| [AllEvenGRH](Proof/AllEvenGRH.lean) · [CheckCounts](Proof/CheckCounts.lean) | 全域定理、逐区间接合、按重数计数及二元表示缺席时的推论 |
| [SpectralChen](Proof/SpectralChen/) | 特征与梅林变换、素数窗、反射样本、带符号比较和区间估计 |
| [Chen](Proof/Chen/) | 零点假设、有限核验、算术估计、八段紧区间、无穷尾段和基数下界 |
| [外部解析引理](third-party/ATTRIBUTION.md) | 九份按字节固定的 Lean 源码、作者、[声明](third-party/NOTICE)和[摘要](third-party/sources.json) |
| [构建程序](scripts/replay.py) · [内核重放](scripts/KernelReplay.lean) | 导入分析、编译、公理检查和证明重放 |
| [证明索引](PROOF_MAP.md) · [文件校验表](CHECKSUMS.sha256) | 论文与 Lean 的对应关系、核验细节和发布文件的 SHA-256 |

两份 PDF 已随附。在 [paper](paper/) 下运行 `tectonic --untrusted characters-zh.tex` 和 `tectonic --untrusted characters.tex` 可重新排版。中文版由 `ctex` 调用 Fandol 字体。

[引用信息](CITATION.cff) · [Apache License 2.0](LICENSE) · [版权与来源](NOTICE)

GPT-6.3 协作。
