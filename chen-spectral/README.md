# 陈氏定理的一个谱证明

**ZHE WEI**　·　*A spectral proof of Chen's theorem*  
反射对上的交叉矩　·　Cross moments on reflected pairs

对每个充分大的偶数 $N$，本文证明，在 $[N/4,3N/4]$ 中有超过 $\mathfrak S(N)N/(74\log^2 N)$ 个素数 $p$，使得 $N-p$ 是素数或两个素数的乘积。两个素数可以相同。证明把问题化为反射算子的矩阵元，利用真实整数对上的带符号交叉矩和因子层上的投影能量得到严格正值。定理及其所需的解析估计均有无条件的 Lean 证明。

[中文简本](papers/zh/short.pdf) · [中文详本](papers/zh/full.pdf) · [English short version](papers/en/short.pdf) · [English full version](papers/en/full.pdf) · [Lean 主定理](lean/SpectralChen/SharpCount.lean) · [核验入口](lean/Audit.lean)

## 定理

用 $\Omega$ 按重数计素因子个数。对 $i=1,2$ 令

$$
R_i(N)=\#\{p<N\mid p\text{ 是素数},\ N-p\ge2,\ \Omega(N-p)=i\}.
$$

令 $\mathcal I_N=\{m\in[N/4,3N/4]\cap\mathbb N\mid (m,N)=1\}$。在两类表示中，凡 $N-p\notin\mathcal I_N$ 的都计入 $R_{\rm out}(N)$。奇异级数取为

$$
\mathfrak S(N)=
2\prod_{\ell>2}\left(1-\frac1{(\ell-1)^2}\right)
 \prod_{\substack{\ell\mid N\\\ell>2}}\frac{\ell-1}{\ell-2},
$$

其中 $\ell$ 遍历素数。存在 $N_0$，使每个 $N\ge N_0$ 的偶数都满足

$$
\boxed{\displaystyle
 R_1(N)+R_2(N)>
 R_{\rm out}(N)+\frac{\mathfrak S(N)N}{74\log^2N}.}
$$

这里 $\mathfrak S(N)\ge1$，因而必有合法表示。计数按 $p$ 进行。交换另两个素因子的次序不增加计数，素数平方贡献一次。证明给出渐近阈值的存在性。

## 正性从哪里来

写 $H=\mathfrak S(N)N/(2\log^2N)$。取 $P$ 为素数指示函数，$S$ 为 $\Omega\in\{1,2\}$ 的指示函数，定义

$$
[J,K]_N=\frac1H\sum_{m\in\mathcal I_N}J(m)K(N-m).
$$

这就是模 $N$ 单位群上反射 $m\mapsto-m$ 的一个矩阵元。把行端的两个对数差分记作 $A,B$，列端的两个记作 $U,V$。取 $b=2/5-10^{-16}$、$c=3/20$ 和 $\gamma=3/10$。在 $\Omega(m)\ge3$ 且 $A(m)\ne0$ 时令 $r=(B/A)_+$，其余位置令 $r=0$。$U$ 与 $V$ 的轮廓在短波形方向上有相同的投影，在素数处的取值却不同。这一差别同时给出两条关系。

- 在素数列上，$V/U=s_0>1$。解标量方程 $s_0 h+h^2/(4\gamma)=r$，可精确扣除行端的正超额。允许第二个素因子后，扣除只从 $\Omega(m)=3$ 开始。
- 在全部真实反射对上，$[G,U(V-U)]_N=o(1)$，其中 $G=A^2h$。这个等式保留同一行权和两项的符号。列端完成平方后，只需支付 $\Omega(N-m)\ge4$ 的投影能量。

下表固定归一化和参数。所列数值都是相应下界表达式的值域。前两行使用同一个经过核验的代价上界，第三行仅改变扣除的起始层。相关结论见 [Comparison.lean](lean/SpectralChen/Comparison.lean) 和详本第 11–12 节。

| 对真实整数对所作的运算 | 充分大偶数上的结果 |
| --- | ---: |
| 保留交叉矩的符号 | $>0.001627$ |
| 在求和前将交叉矩的被加数逐个取绝对值 | $<-0.000018$ |
| 只准素数伙伴，从第二层就扣除正超额 | $<-0.15$ |

第三行与原净值的差超过 $0.309$。这些比较测量同一论证能保证的下界。由第一行和 $bc<0.06$ 得 $[S,P]_N>1/37$，乘上 $H$ 就得到定理中的分母 $74$。

沿正交方向把 $U$ 连续变为 $U+\theta(V-U)$，在每一行重新选取最优系数。对每个充分大的偶数，所得下界是 $\theta\in[0,1]$ 的严格凹函数，且只从负到正穿过零点一次。两端下界的极限之差超过 $0.013$。详本第 13.5 节给出这个比较，整数反射对的集合始终固定。

### 谱方法的层次

| 空间 | 算子与估计 | 用途 |
| --- | --- | --- |
| 模 $N$ 单位群 | 反射对合与乘法特征分解 | 固定 $N$ 写出完整计数，定位下界核在大导子上的带符号贡献 |
| 算术级数的特征空间 | 加法采样算子、Gauss 变换和乘法大筛 | 控制真实素数及素数乘积的非主特征误差，模数指数至多为 $1/2-10^{-16}$ |
| 对数直线 | 平移差分和 Fourier–Mellin 反演 | 从局部因子提取奇异级数，计算行列轮廓的内积 |
| 因子长度单纯形的直和 | 按长度标记所得的等距映射和剩余区间上的反射 | 将无穷多个因子层化为至多三维的积分，分别估计两个特征空间 |

解析部分使用 Dirichlet 级数、零点估计、分部求和及卷积恒等式。差分展开含有截断的 Möbius 约数和。正性由上面的带符号矩阵元和投影界产生。证明不调用陈氏定理、现成筛法下界、圆法主次弧估计或分布水平超过 $1/2$ 的定理。各版构造对谱信息的不同用法见[证明迭代](history.md)。

## 阅读和复核

| 文件 | 内容 |
| --- | --- |
| [history.md](history.md) | 从四次根权、双分量权到反射对交叉矩，逐版记录关键不等式和替换依据 |
| [中文简本 PDF](papers/zh/short.pdf) · [TeX](papers/zh/short.tex) | 共 13 页。从反射对合到固定模数谱分解，给出证明主线和两项比较 |
| [中文详本 PDF](papers/zh/full.pdf) · [TeX](papers/zh/full.tex) | 共 74 页。从原始计数展开全部估计、求积和同参数检验 |
| [English short PDF](papers/en/short.pdf) · [TeX](papers/en/short.tex) | 13 pages. Spectral construction, quantitative bound and conductor decomposition |
| [English full PDF](papers/en/full.pdf) · [TeX](papers/en/full.tex) | 71 pages. Detailed proofs of the arithmetic estimates, integral bounds and sign comparisons |
| [lean/README.md](lean/README.md) | 编译指令、公开定理、论文与代码的对应表、全部 267 个子模块的阅读索引 |
| [lean/SpectralChen.lean](lean/SpectralChen.lean) · [lean/Audit.lean](lean/Audit.lean) | 库入口与定理类型、公理依赖检查 |
| [certificates/README.md](certificates/README.md) · [run.py](certificates/run.py) | 六组有理数计算的输入、舍入方向、顺序和统一执行入口 |
| [NOTICE](NOTICE) · [LICENSE](LICENSE) | 随附特征和证明的来源、修改范围与 Apache 2.0 许可文本 |

### 验证顺序

1. **从陈述开始。** 先读简本第 1、3、8 节，核对表示数、第二个素因子的作用和符号。详本第 1–11 节给出主定理，第 12–15 节检验支撑正性的各项信息。
2. **复算论文的有限估计。** 在仓库根目录用 Python 3.12 运行以下命令，只需标准库。保留断言。

```sh
python -B certificates/run.py
```

3. **核验形式证明。** 安装 Git 和 elan，在仓库根目录依次执行下列命令。工具链、Mathlib 与其传递依赖均已锁定。首次运行需取得这些依赖。

```sh
cd lean
lake exe cache get
lake build SpectralChen
lake env lean -DautoImplicit=false Audit.lean
```

4. **检查结论。** `SpectralChen.PaperCount.sharp_statement` 的分母为 $74$。`SpectralChen.ordinary_explicit` 直接打印素数和及素数乘积两种表示。`SpectralChen.Audit.central_count` 给出中心计数的严格下界 $N/(74\log^2 N)$，陈述只含 Lean 和 Mathlib 的通用符号。`#print axioms` 的 27 项检查均应只列出 `propext`、`Classical.choice`、`Quot.sound`。Lean 在源码中核验自身使用的积分界，构建过程无需运行 Python。
5. **重排论文。** 四个 TeX 文件都可单独编译，图形由 TikZ 生成。回到仓库根目录运行以下示例，将路径换成表中任一源文件即可。使用 XeLaTeX 时，中文版需要 ctex 与中文字体，交叉引用和目录需重复编译至稳定。

```sh
tectonic -X compile papers/en/full.tex
tectonic -X compile papers/zh/full.tex
```
