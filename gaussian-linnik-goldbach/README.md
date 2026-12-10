# 虚二次域 Linnik–Goldbach 问题的显式上界

**ZHE WEI** · [中文论文](paper/gaussian-zh.pdf) · [English paper](paper/gaussian-en.pdf) · [English abstract](#english)

## 摘要

**仅假设 Dirichlet RH 的七幂定理。** 对高斯域导子范数至多 $X^{199/500}$ 的主弧，证明了显式公式中远零点项的平方平均界，并控制了本原特征在较大模上的诱导重数，使得这一范围内的 Hecke 主弧逼近只需无条件零密度与 Dirichlet RH。再对七幂、五幂计数的有符号组合估计主项与余项，得到归一化主项大于 $0.814$、余项绝对值小于 $0.784$。因此，每个偶高斯整数都是两个素元与至多七个 $1+i$ 的正整数次幂之和。

**Hecke GRH 下的六幂定理。** 对高斯素元的平移序列，证明了一维筛上界，并精确扣除了幂和二阶矩的主弧对角贡献，使得二十步指数矩足以控制六幂余项。归一化主项大于 $1.118$，余项绝对值小于 $1.109$。因此，在包括角度型的 Hecke GRH 下，每个偶高斯整数都可用两个素元和恰好六个 $1+i$ 的正整数次幂表示。

**固定虚二次域的显式上界。** 对任意固定虚二次域 $F=\mathbf Q(\sqrt{-d})$，以 $u=2\sqrt{-d}$ 为底，证明了两列幂 $u^{2j}$、$u^{2j+1}$ 的同时大值界，并给出带显式常数的素元对筛界与乘法阶平均，使得在 $F$ 的 Hecke GRH 下可取显式的 $K_F=2k_F$。结论适用于落在所有范数为二的素理想中的目标；可取 $k_F$ 个偶数次幂与 $k_F$ 个奇数次幂。该定理有独立的证明，不使用前两项的高斯域数值估计。

三项结论均允许素元取全部单位伴随元，指数可以重复。高斯偶元指能被 $1+i$ 整除的高斯整数。

## 文件索引 / Files

| 文件 / File | 用途 / Purpose |
|---|---|
| [`paper/gaussian-zh.tex`](paper/gaussian-zh.tex)、[`paper/gaussian-en.tex`](paper/gaussian-en.tex) 及对应 PDF | 中英文论文入口与排版稿，两版均含三个主定理 / Chinese and English entry points and PDFs; each contains all three theorems |
| [`paper/article.tex`](paper/article.tex)、[`paper/setup.tex`](paper/setup.tex) | 共用标题、摘要、记号、傅里叶归约、奇异级数、一维筛与 Romanov 平均 / Shared front matter, Fourier reduction, singular series, sieve, and Romanov average |
| [`paper/hecke.tex`](paper/hecke.tex)、[`paper/dirichlet.tex`](paper/dirichlet.tex)、[`paper/deviations.tex`](paper/deviations.tex) | 六幂证明、七幂的扩张主弧与零点平方平均、条件矩及有符号计数 / Six-power proof, enlarged arcs and zero-wave mean square, block moments and the signed count |
| [`paper/quadratic.tex`](paper/quadratic.tex) | 第三个定理：固定虚二次域的显式公式和独立证明 / The third theorem: explicit formula and stand-alone proof for fixed imaginary quadratic fields |
| [`paper/density.tex`](paper/density.tex)、[`paper/certificates.tex`](paper/certificates.tex)、[`paper/references.tex`](paper/references.tex) | 混合零密度推导、整数核验算法及参考文献 / Hybrid density argument, integer certificate algorithms, and references |
| [`verify-six.mjs`](verify-six.mjs) | 六幂的二十步指数矩与两条高斯证明共用的 Romanov 截断 / Twenty-step moment for six powers and the shared Romanov truncation |
| [`verify-dirichlet.mjs`](verify-dirichlet.mjs) | 七幂的二十四步指数矩、定向矩、条带不等式及有符号局部卷积 / Twenty-four-step and directional moments, strip enclosure, and signed local convolutions for seven powers |
| [`GaussianLinnik.lean`](GaussianLinnik.lean)、[`GaussianLinnik/Audit.lean`](GaussianLinnik/Audit.lean) | Lean 模块总入口与主要定理的公理审计 / Lean library entry point and axiom audit |
| [`Gaussian.lean`](GaussianLinnik/Gaussian.lean)、[`Fourier.lean`](GaussianLinnik/Fourier.lean) | 高斯素元表示、平移保估值、二维环面正交性和带权表示计数 / Gaussian representations, valuation, torus orthogonality, and weighted counts |
| [`ZeroWaves.lean`](GaussianLinnik/ZeroWaves.lean)、[`Romanov.lean`](GaussianLinnik/Romanov.lean) | 角度分块、Parseval、平方范数替换；乘法阶计数与三角加权平均 / Angular blocks, Parseval, norm replacement, and order-counting inequalities |
| [`Deviations.lean`](GaussianLinnik/Deviations.lean)、[`MomentConstants.lean`](GaussianLinnik/MomentConstants.lean)、[`Region.lean`](GaussianLinnik/Region.lean) | 条件矩插值和 Markov 界、指数矩取整与速率、583 条带的多项式界 / Interpolation and Markov, moment rounding and rates, and the 583-strip polynomial bound |
| [`LocalCertificate.lean`](GaussianLinnik/LocalCertificate.lean)、[`Circle.lean`](GaussianLinnik/Circle.lean) | 小理想局部卷积；从六幂、七幂的弧界导出表示 / Local convolutions and the six- and seven-power representation theorems from arc estimates |
| [`data/certificates.txt`](data/certificates.txt)、[`data/lean-audit.txt`](data/lean-audit.txt) | 有限核验输出与 Lean 公理审计记录 / Certificate output and Lean axiom audit |
| [`lean-toolchain`](lean-toolchain)、[`lakefile.toml`](lakefile.toml)、[`lake-manifest.json`](lake-manifest.json) | 固定 Lean、Mathlib 及传递依赖 / Pinned Lean, Mathlib, and transitive dependencies |
| [`scripts/check-lean.ps1`](scripts/check-lean.ps1)、[`.gitignore`](.gitignore) | Windows 串行低工作集编译；排除构建产物 / Serial low-working-set compilation on Windows; exclusions for build artifacts |

## 验证顺序 / Verification

1. **阅读三个定理及解析推导。** 由任一语言的论文追踪奇异级数、主弧和小弧估计、定向界与主项比较。第三个定理从数域对偶环面及理想格点估计独立推出。
2. **复算有限证书。** 在项目根目录用 Node.js 20 或更新版本执行，结果与 [`data/certificates.txt`](data/certificates.txt) 比对。无需安装 Node 依赖。

   ```sh
   node verify-six.mjs
   node verify-dirichlet.mjs
   ```

3. **编译 Lean 并核对公理。** Lean 对应两条高斯证明：论文给出 Hecke 显式公式、零密度、Vaughan 和与筛的解析估计；Lean 核验相应的傅里叶计数、平方范数不等式、有限比较及弧界到表示的推导。七步有符号卷积和及所枚举行的有效性用 `native_decide` 检查。安装 Elan 后，在项目根目录执行：

   ```sh
   lake exe cache get
   lake build GaussianLinnik
   lake env lean GaussianLinnik/Audit.lean
   ```

   Windows 上可复用相同版本的已编译 Mathlib 缓存。串行脚本每次以一个线程检查一个模块，并通过现有分页文件控制驻留内存；可按需要设置 `-WorkingSetMiB`。

   ```powershell
   .\scripts\check-lean.ps1 -Lean 'X:\lean\bin\lean.exe' -Packages 'X:\cache\.lake\packages'
   ```

4. **重建 PDF。** 在 `paper/` 下用 Tectonic 编译两份入口；也可用 XeLaTeX 各编译两遍。中文需要 `ctex` 和 Fandol 字体。

   ```sh
   tectonic gaussian-zh.tex
   tectonic gaussian-en.tex
   ```

<a id="english"></a>
## English abstract

We prove three Linnik–Goldbach results. First, under Dirichlet RH, a square mean of the far Hecke zero terms and an induction-multiplicity bound give a major-arc approximation up to conductor norm $X^{199/500}$. The signed difference of the seven- and five-power counts then gives at most seven positive powers of $1+i$ for each even Gaussian integer. Second, under angular Hecke GRH, a sieve on translates of primes, subtraction of the major-arc diagonal, and a twenty-step moment give a representation with exactly six powers. Third, for each fixed imaginary quadratic field under Hecke GRH, independent torus coordinates for the even and odd powers of $2\sqrt{-d}$ and a lattice second-moment estimate give an explicit $K_F=2k_F$. This third theorem has a separate proof and applies to targets lying in all prime ideals of norm two.

**Verification order.** Read either edition of the paper for the analytic estimates. Run the two Node programs and compare their output with `data/certificates.txt`. Use the pinned Lake project to build the Lean library and run `GaussianLinnik/Audit.lean`; the Lean theorems assemble the two Gaussian representations from the stated arc estimates. The final step above rebuilds either PDF from the same sources.
