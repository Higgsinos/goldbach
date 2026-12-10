# Computational supplement: twelve powers

This supplement specifies the constants and parameters of the
twelve-power coefficient estimate in the [paper](paper/linnik-en.pdf),
starting from Dirichlet GRH. The computation in
[`verify_linnik12.py`](verify_linnik12.py) uses the interval routines
of [`verify_linnik.py`](verify_linnik.py); its recorded output is in
[`data/verify_linnik12.out`](data/verify_linnik12.out).

## 1. Setup and the coefficient to be estimated

Put \(H=(2^{13}-2)2^{61}+4\cdot10^{18}\), \(c=101/800\), and take
even \(N>H\). Let \(\ell=\log N\), \(L=\lfloor\log_2(cN)\rfloor\),
and \(J=L-2\); then \(\ell>51\) and \(L\ge71\). Use \(w_N,T,V_N,E_2,\nu\)
as in [the eighteen-power proof](linnik-proof.md), in particular
\[
 w_N(t)=\sin^2(\pi t/N)\mathbf1_{[0,N]}(t),\quad
 T(\alpha)=\sum_p(\log p)w_N(p)e(p\alpha),\quad
 V_N(\beta)=\int_{\mathbb R}w_N(t)e(\beta t)\,dt,\quad
 d\nu=\frac{|T|^2}{2E_2}d\alpha,\quad E_2=\frac{3N}{8}.
\]
The Fejér average is
\[
 z(\alpha)=J^{-1}\sum_{j=1}^L w_j e(2^j\alpha),\qquad
 (3w_1,\ldots,3w_L)=(1,2,3,\ldots,3,2,1).
\]
It is the average of \((e(\theta)+e(2\theta)+e(4\theta))/3\) over
\(\theta=2^j\alpha,\ 1\le j\le J\). The v3 square identity proves
that each such three-term average belongs to the disk
\(\mathcal B=\{|z-1/5|\le4/5\}\): with \(t=\cos(2\pi\theta)\) the
difference of squared radii is
\[
 \frac2{45}(1-t)
 \left[24(1-t)(t+5/8)^2+2(t+27/32)^2+103/512\right].
\]
This also gives \(z(\alpha)\in\mathcal B\) by convexity. For \(d=8,9,10\)
put
\[
 P_d(z)=z^{12-d}\left(\frac{z-1/5}{4/5}\right)^d
       =z^2 Q_d(z).
\]
On \(\mathcal B\), \(|P_d(z)|\le |z|^2\). We estimate
\[
 {\cal I}_d(N)=\frac1{2E_2}\int_{\mathbb T}
                    T(\alpha)^2 P_d(z(\alpha))e(-N\alpha)\,d\alpha.
 \tag{26}
\]
It is real since its Fourier coefficients are real.

If \(N\) has no representation with exactly 12 positive powers of
two, then every term of (26) from a tuple of \(k\le12\) powers
whose sum is \(\ge24\) vanishes. Indeed, that tuple could be split
into 12 terms: while there are fewer than 12 terms some term must
exceed 2, and splitting such a term preserves the sum. If \(b_k\)
is the number of ordered \(k\)-tuples of \(1,2,4,8\) with sum
less than 12, expansion of \(P_d\) now gives
\[
 |{\cal I}_d(N)|\le U_d^{\rm small}
 :=\frac43\,\ell^2(5/4)^d
       \sum_{k=12-d}^{11}\binom d{12-k}\frac{(1/5)^{12-k}b_k}{J^k}.
 \tag{27}
\]
For a fixed shift there are at most \(N\) ordered prime pairs of
the required sum, each of weight at most \(\ell^2\); the \(w_j\)
are at most 1. This explains the normalization in (27). The
verifier counts \(b_k\) by convolution on the integer states
0 through 11. All sums have ordinary primes, so no prime-power
correction is needed in (27).

## 2. GRH bounds for the prime sum

### 2.1 Ordinary arcs

Let \(Q=\lfloor N^{1/4}/4\rfloor\) and
\(D_r=4+(N^{1/4}/(4r))^{1/3}\). Let \(\mathfrak M\) be the union of
the arcs \(|N\beta|\le D_r\) about \(a/r\) and \(a/r+1/2\) for
odd squarefree \(r\le Q\) and reduced \(a\). They are disjoint:
the reduced denominators are at most \(2Q\) and the total width
of two arcs is at most \(2D_1/N<1/(2Q)^2\). Define \(M\) on
\(\mathfrak M\) by \(\mu(q)V_N(\beta)/\phi(q)\) where \(q\) is the
actual denominator \(r\) or \(2r\).

We use the smoothed explicit formula (1)–(2), the two-sided zero
count (3), and the exponential zero envelope (4)–(7) from
[`linnik-proof.md`](linnik-proof.md). Those derivations apply here:
the parameters particular to the eighteen-power case entered
only when numerical bounds were assigned. In the convolution
estimate of its Section 1.3 use \(51\) instead of \(54\) as the
logarithmic lower bound. The paired zero-sum contribution to
\(|T|\), after dividing by \(N^{3/4}\ell\), is bounded by the
same integral \(2\int_0^\infty K(u)H(u)\,du\) with this change.
For an ordinary arc the unpaired character bound divided by
\(\sqrt{ND_r}\ell\) instead uses
\[
 H_M(u)=\sqrt\pi\left[
 \left(\frac{\sqrt{3.35+0.63u}}\pi+\frac{0.33}{\sqrt5}\right)
 \left(\frac14+\frac{\log(52+10u)}{51}\right)
 +\frac7{51\sqrt5}\right].
\]
Indeed \(q\le N^{1/4}/2,\ qD_r\le5N^{1/4}/2,\ D_r\ge5\), so
the argument \(q_+(2s+1)\) of the zero-envelope logarithm is
at most \(N^{1/4}(52+10u)\). The verifier encloses both integrals
by rectangles of width \(1/128\) through 32 with the explicit
tail from the eighteen-power proof. That tail is still valid:
for \(u\ge32\) use \(S(u)\le4u\), \(\log(52+10u)\le\log(25u)
\le2\sqrt u\) and \(\log(3(2S(u)+1))\le\log(25u)\).
The resulting major integral is \(<1.97\).

On \(\mathbb T\setminus\mathfrak M\) use Dirichlet approximation
with \(q\le\lfloor\sqrt N\rfloor\) and \(|N\beta|\le1.000001\sqrt N/q\).
If \(\mu(q)\ne0\), let \(r\) be the odd part of \(q\). For \(r>Q\),
the pole bound \(|V_N|\le N/2\) and
\(r/\phi(r)\le\sqrt{1+2\log r/\log3}\) give a normalized pole
at most \(2\sqrt{1+\ell/(2\log3)}/\ell\), using monotonicity
of the totient majorant divided by \(r\).
For \(r\le Q\) the pole on the complement satisfies
\[
 |V_N(\beta)|\le\frac{N}{2\pi |N\beta|\,|(N\beta)^2-1|},
 \qquad |N\beta|>D_r .
\]
Its normalized contribution is at most
\(2\sqrt{1+\ell/\log3}/(\pi\ell)\).
The errors (2) and the omitted primes dividing \(q\), after the
Gauss-sum bound, cost less than \(0.031\) in this normalization:
the prime powers cost \(1.4262/\ell\); the vertical error is
at most \(8\ell/(N^{3/4}\ell)\), as in the eighteen-power proof
(its displayed linear estimate already holds for \(\ell\ge51\));
the remaining terms are bounded by
\((2\log q+2)/(N^{1/2}\ell)\).
This proves
\[
 \sup_{\alpha\notin\mathfrak M}\frac{|T(\alpha)|^2}{2E_2}
                 \le 13\sqrt N\,\ell^2.                    \tag{28}
\]

On the ordinary arcs \(qD_r<1.000001\sqrt N\), so the same
vertical estimate is available. In the normalization
\(\sqrt{ND_r}\ell\), the \(1.97\) zero-sum bound plus (2)
and the \(\log q\) correction is \(<2\). Additive orthogonality
as in (7) gives
\(\sum_a^*|T(a/q+\beta)-M_q(\beta)|^2\le4qND_r\ell^2\).
The paired denominators \(r,2r\), followed by integration over
the widths, imply
\[
 R:=\frac1{2E_2}\int_{\mathfrak M}|T-M|^2
 \le \frac{32\ell^2}{N}\sum_{\substack{r\le Q\\r\ {\rm odd}}}rD_r^2
 \le25.01\,\ell^2N^{-1/2}.
\]
For the last step, \(rD_r^2\) increases to \(25N^{1/4}/4\)
at \(r=N^{1/4}/4\); there are at most \((N^{1/4}/4+1)/2\)
odd \(r\)'s and \(Q>90000\).
The odd totient bound
\(\sum_{r\le Q,\ r\text{ odd squarefree}}1/\phi(r)\le
\tfrac12\log Q+1.5\) from (19) of `linnik-proof.md` applies
also for \(Q\ge90000\), since its final bound
\(0.64+0.71/2+7Q^{-1/4}\) is still \(<1.5\).
By Cauchy–Schwarz, both normalized replacement errors obey
\[
 \frac1{2E_2}\int_{\mathfrak M}\bigl||T|^2-|M|^2\bigr|,
 \quad \frac1{2E_2}\int_{\mathfrak M}|T^2-M^2|
       \ \le\ 2\sqrt{(\ell/8+1.5)R}+R <0.005 .             \tag{29}
\]
The final expressions decrease above \(\ell=51\).

### 2.2 Extra dyadic neighborhoods

For \(71\le L<90\), let \(\mathfrak D\) be the union of the arcs
of radius \(2^{-32}/q\) about reduced \(a/q\) for \(q=2^k\),
\(0\le k\le40\). In using a union we only need an upper bound,
so overlaps are harmless. For \(L\ge90\) take \(\mathfrak D\) empty.
We prove
\[
 \nu(\mathfrak D\setminus\mathfrak M)<0.006 .               \tag{30}
\]

For one \(q=2^k\) let \(B=N2^{-32}/q>3.9\), \(T_0=4\pi B\).
Consider a primitive inducing character \(\chi^*\), and the zero
contribution to (1) for \(|N\beta|\le B\).
For the truncated contribution \(|\gamma|\le T_0\), Plancherel
in the variable \(N\beta\) bounds its squared norm with respect to
\(d\beta\) by
\[
 \int_0^1 \frac{w(t)^2}{t}
    \left|\sum_{|\gamma|\le T_0}N^{i\gamma}t^{i\gamma}\right|^2dt .
\]
On writing \(y=\log t\), majorize \(w(t)^2\) by \(\pi^2 t^2\)
and extend using the kernel \(\pi^2e^{-2|y|}\) on \(\mathbb R\).
The resulting matrix has entries \(4\pi^2/(4+(\gamma-\gamma')^2)\).
The Hadamard logarithmic derivative of the completed \(L\)-function
at \(5/2+i\gamma\), and GRH, give
\[
 \sum_{\gamma'}\frac4{4+(\gamma-\gamma')^2}
       \le \log(q_+(|\gamma|+6))+12 \le 1.24\,\ell
       \quad(|\gamma|\le T_0).
\]
For the first inequality, after taking twice the real part the
conductor contributes \(\log(q^*/\pi)\), the digamma term is
\(\le\log(|\gamma|+6)+7\) by the bound used in (2), and
\(2|\zeta'/\zeta(5/2)|<1.2\) by the sum-integral bound
\(\sum_{n\ge2}(\log n)n^{-5/2}\le (3/2)^{-2}+(5e/2)^{-1}<0.6\).
In the zeta case the two simple poles contribute at most
\(2(1/(5/2)+1/(3/2))\). The second inequality follows from
\(q_+(T_0+6)<N\) and \(\ell>51\). The two-sided zero count (3)
gives \(N_{\chi^*}(T_0)\le4.1 B\ell\). Thus the truncated
contribution has norm \(<\sqrt{10\cdot1.24\cdot4.1 B}\,\ell\).

For the tail \(|\gamma|>T_0\), use the logarithmic integration
variable \(y=\log t\) with amplitude \(f(y)=t^{1/2}w(t)\)
and phase \(\varphi(y)=\gamma y+2\pi N\beta t\).
Here \(|\varphi'|\ge|\gamma|/2\) and
\(|\varphi''|,|\varphi'''|\le|\gamma|/2\).
The \(L^1(dy)\) norms of \(f,f',f''\) are at most \(1.1,2.65,12.4\),
from the first and second derivatives of \(w\).
Two integrations by parts then give
\[
 |\mathcal W_{w e(N\beta\,\cdot)}(1/2+i\gamma)|
 \le (4\|f''\|_1+12\|f'\|_1+16\|f\|_1)/|\gamma|^2
 <100/|\gamma|^2.
\]
The \(f\) and \(f'\) endpoint terms vanish. By (3),
\(\sum_{|\gamma|>T_0}|\gamma|^{-2}\le
2\int_{T_0}^\infty N_{\chi^*}(t)t^{-3}dt<0.67\ell/T_0\);
to check the last inequality use \(q_+T_0<N\), \(T_0>49\),
and integrate \( (t/\pi)\log(q_+t)+0.247\log(q_+t)+6.894\).
The zero tail therefore has \(L^2(d\beta)\) norm at most
\(\sqrt{2B}\,67\ell/T_0\).
The error (2) and the omitted primes together cost at most
\(1.44\sqrt N\) pointwise at each \(q,a\) before the
\(\sqrt q\) from (7): divide (2) by \(\sqrt N\), use
\(U=2\pi B+7\), \(q(U+3)<N\) and \(51<\ell<65\).
Adding by Minkowski and using (7) gives
\[
 \sum_{a\bmod q}^* \int_{|N\beta|\le B}|T-M_q|^2d\beta
                       \le 90\,qB\,\ell^2 .
\]
Indeed the normalized norm constant is bounded by
\(\sqrt{10\cdot1.24\cdot4.1}+\sqrt2\,(67/(4\pi\cdot3.9)+1.44/51)<\sqrt{90}\).
The square of the expression on the left is less than \(82.874072\).
For \(q\ge4\) the pole vanishes. For \(q=1,2\) use
\(|T|^2\le2|M_q|^2+2|T-M_q|^2\), and on
\(\mathfrak D\setminus\mathfrak M\) the pole-tail mass is bounded by
\(2\Delta(5)\), where
\[
 \Delta(b)=\frac4{15\pi^2(1-b^{-2})^2b^5}
       \ge E_2^{-1}\int_{|N\beta|>b}|V_N(\beta)|^2\,d\beta .
\]
Summing with \(qB=N2^{-32}\) now gives
\((4/3)90\cdot43\cdot2^{-32}\ell^2+2\Delta(5)<0.005095<0.006\).

## 3. Weighted two-prime sieve

For \(h\) a positive even shift with \(h/N\le c\), write
\(g_h^*(t)=w(t)w(t+h/N)\). Equation (16) of `linnik-proof.md`,
with this product weight, holds here for \(q\le\sqrt N\):
the Mellin bound \(\min(1.1,27.5/u^2)\) on the critical line
uses only \(|(g_h^*)''|\le6\pi^2\), and gives a zero contribution
\((3.78\log q_++8)\sqrt N\). With \(v=0\), the remainder (2)
is at most \(2\sqrt N\) for \(N>H\), \(q\le\sqrt N\).

Use the Selberg weights from Section 2 of `linnik-proof.md`
on odd squarefree \(d<z_0\) coprime to \(h\). Let
\[
 g(d)=\prod_{p\mid d}(p-2)^{-1},\qquad
 G_h=\sum_{d<z_0,\ (d,2h)=1}^{\rm sf} g(d),\qquad
 D_h=\sum_{d<z_0,\ (d,2h)=1}^{\rm sf} d\,g(d).
\]
In addition to the quadratic main term \(1/G_h\), there is an
exact formula for the sum of the absolute weights:
\[
 \boxed{\ \sum_d|\lambda_d|=\frac{D_h}{G_h}\ }.             \tag{31}
\]
To see it, expand
\(|\lambda_d|=\phi(d)g(d)G_{hd}(z_0/d)/G_h\)
and group \(u=dv\) in the double sum. For fixed \(u\) the inner
sum is \(\sum_{d\mid u}\phi(d)=u\). This lets the remainder use
\((D_h/G_h)^2\) in place of the square of the support size.

Let \(W_9(s)=9\sum_{j=1}^{L-s}w_j w_{j+s}\),
\(a_s=W_9(s)/(9J^2)\), and set \(G_s=G_{2^s-1}\), \(D_s=D_{2^s-1}\)
in the odd sieve. For shifts \(2^{j+s}-2^j\) these are the correct
parameters regardless of \(j\). If \(N\in[N_l,N_u]\) and
\(z_0^2\le\sqrt{N_l}\), the weighted quadratic moment
\(C_{\rm pair}=\int|z|^2d\nu\) is at most
\[
 \log N_u\left[
 \sum_{s=1}^{L-1}\frac{a_s}{G_s}
 +\frac{8(3.78\log(z_0^2)+10)}{3\sqrt{N_l}}
           \sum_{s=1}^{L-1} a_s (D_s/G_s)^2
 +\frac{a_0}{2}\right]
 +\frac{4z_0(\log N_u)^2}{3N_l}+10^{-6}.                 \tag{32}
\]
For each pair of prime summands apply the Selberg majorization
with \(\log(p+h)\le\ell\) and progression \(p\equiv-h\bmod[d,e]\).
The main integral is at most \(E_2\); the two signs of a shift
cancel the 2 in \(2E_2\). The term \(4z_0(\log N_u)^2/(3N_l)\)
covers prime \(p+h<z_0\) and the \(10^{-6}\) covers the
weighted \(q=1\) prime-sum error on the diagonal. For example on
the diagonal the relative error before the \(\ell a_0/2\)
factor is \(\le (8/3)(3.78\log3+10)N^{-1/2}\).
The verifier sums \(G_s,D_s\) with integer fixed-point lower
and upper bounds respectively.

On the infinite tail we instead use \(z_0=\lfloor N^{1/5}/4\rfloor\)
and \(\sum|\lambda_d|\le0.419z_0\), as justified in the eighteen-power
proof. Its elementary bound \(G_1(z_0)\ge(128/175)(\ell/5-0.16)\)
applies here. The main off-diagonal factor \(1.279\) in (17) of
that proof is replaced by \(1.279+C_0 E_L\), with \(E_L\)
defined and justified below. The diagonal is \(<0.37\) on
this tail, by the diagonal estimate just given and
\(\ell\le (L+1)\log2+\log(800/101)\). These error bounds and
the scalar ratio \(\ell/(\ell/5-0.16)\) decrease, so the verifier
evaluates them at \(L=120\), \(N=2^{120}/c\).

## 4. Arithmetic on the ordinary arcs

For odd squarefree moduli in a set \(\mathcal V\) define
\[
 {\cal A}_f(\mathcal V)=
 \sum_{q\in\mathcal V}\frac1{\phi(q)^2E_2}
  \sum_{(a,q)=1}\int_{\mathbb R}|V_N(\beta)|^2
                         f(z(a/q+\beta))\,d\beta .
\]
The normalization incorporates both twins. Write \(\mathcal V_Q\)
for all such moduli through \(Q\). The full model quadratic
is denoted by \({\cal A}_2\), taking \(f(z)=|z|^2\).
For even nonzero \(h\) the full Ramanujan series is
\(\mathfrak S_*(h)=C_0\sum_{d\mid h}^{\rm odd,sf}g(d)\), where
\(0.6601618158<C_0<0.6601618159\).
Let \(W(h)=\int w_N(t)w_N(t+h)\,dt/E_2\). By Fourier inversion,
\({\cal A}_2(\mathcal V_Q)\) is
\[
 a_0\sum_{q\in\mathcal V_Q}1/\phi(q)
  +J^{-2}\sum_{i\ne j}w_iw_j W(2^i-2^j)
      \sum_{q\in\mathcal V_Q}\frac{c_q(2^i-2^j)}{\phi(q)^2}.
 \tag{33}
\]
The translation estimate gives
\(0\le1-W(h)\le (2\pi^2/3)(h/N)^2\).

For \(d\) odd squarefree, set \(e_d=\operatorname{ord}_d(2)\)
(\(e_1=1\)). The off-diagonal weight of \(d\mid 2^i-2^j\) is
\(p_d=2\sum_{s\ge1,\ e_d\mid s}a_s\). To lower bound the weight
with the extra \(W\), subtract
\[
 \frac{2\pi^2c^2}{3}\frac{2}{J^2}
 \sum_{\substack{s\ge1\\e_d\mid s}}\sum_{j=1}^{L-s}
                   w_jw_{j+s}\left(\frac{2^{j+s}-2^j}{2^L}\right)^2 .
\]
For \(d\le20000\) the verifier computes both sums by exact integer
correlations of \(3w_j\). The order for a squarefree \(d\) is the
least common multiple of the orders for its prime factors; for each
prime \(p\) the order is computed by removing prime factors from
\(p-1\) while preserving the modular-power identity. For larger \(d\)
use the unconditional
[Pintz–Platt–Trudgian](https://arxiv.org/html/1404.5669v2#S1)
constant \(R_0=\sum_d g(d)/e_d<1.93656\).
Specifically, \(\sum_j w_jw_{j+s}\le(J-s)_+\) except at
\(s\in\{L-3,L-2,L-1\}\), with excesses \(1/9,4/9,1/9\).
This follows by multiplying the four boundary weights,
with the interior weights all 1. The triangle contributes
at most \(1/e_d\) by the finite residue-class count on \(J\) exponents.
The total excess after summation over \(d\) with weight \(g(d)\)
is at most
\[
 E_L=\frac8{3J^2}\sqrt{L\log2/\log3}.
\]
Indeed for each relevant \(s\), \(\sum_{d\mid2^s-1}g(d)\le
2\sqrt{k}\) if \(k\ge1\) odd primes divide \(2^s-1\);
the same upper bound with \(2\sqrt{L\log2/\log3}\) is valid
for \(k=0\). To see this when \(k\ge1\), bound the factor
for the \(j\)-th prime by \(2j/(2j-1)\), use \(2\)
for \(j=1\) and \(\sqrt{j/(j-1)}\) for \(j\ge2\).
This bound also proves the excess claim in the sieve tail.

To control the Ramanujan truncation in (33), for each nonzero
shift bound the absolute tail as in (18) of `linnik-proof.md`.
The resulting weighted upper bound is
\[
 \sum_{d\le20000}\frac{p_d}{\phi(d)}B(Q/d)
 + \biggl(R_0-\sum_{d\le20000}g(d)/e_d + E_L\biggr) B(0),
 \qquad
 B(x)=\sum_{\substack{b>x\\b\ {\rm odd,sf}}}\frac1{\phi(b)^2}.
 \tag{34}
\]
Here and below all such \(d\)-sums are over odd squarefree
integers. Bound \(B(0)\) by the Euler product through 50000
times \(\exp(1/49999)\); bound \(B(Q/d)\) by subtracting the
lower prefix through \(\min(50000,\lfloor Q_{\min}/d\rfloor)\).
For the uniform tail take \(1/e_d\) in place of \(p_d\)
in the first sum of (34): the single \(E_L B(0)\) term
then covers the excess for all \(d\).

For the diagonal of (33), \(\tfrac12\log Q\) is a lower bound
for the totient sum, by grouping the odd harmonic sum by
its radical. Equation (19) gives the upper bound
\(\tfrac12\log Q+1.5\). On the tail use \(a_0\le1/J\) and
\(\ell\le (L+1)\log2+\log(800/101)\).
The upper bound on the full off-diagonal mean uses the exact
positive partial sum through 20000, plus the \(R_0\) remainder
and \(E_L\); the lower bound uses just that partial sum with
the shift loss. On the uniform tail the upper bound is
\(1.279+C_0E_L\). The finite lower bound for the *true* quadratic
on \(\mathfrak M\) is obtained by subtracting (34), the mass
\(\Delta(5)(\tfrac12\log Q+1.5)\), and the error \(0.005\)
from (29). Denote it by \(I_{2,\rm lo}\).

### High-order model term off the two principal centers

Select the odd squarefree \(q\le105\), including 1, into \(\mathcal C\).
For the finite slabs their full quadratic is lower bounded directly
by (33) restricted to \(\mathcal C\), expanding the translation
loss in absolute value against each Ramanujan sum.
The term \({\cal A}_{|P_d|}(\mathcal C\setminus\{1\})\) is bounded
by exact trigonometric enclosures at \(a/q\), since for every \(q,a\)
\[
 |z(a/q+\beta)-z(a/q)|\le \frac{7\pi c}{3J}|N\beta|.
\]
Apply this with \(|N\beta|\le1\) and \(1<|N\beta|\le2\),
using mass bounds \(1\) and \(\frac43(2/3-2\log(4/3))\);
for the latter use \(|V_N|/N\le 1/(2|N\beta|(1+|N\beta|))\).
For \(|N\beta|>2\) use the mass \(\Delta(2)\) and \(|P_d|\le1\).
Since \(|P_d|\le |z|^2\) everywhere on the actual image,
the remaining major model contribution can be bounded by
the full quadratic on \(\mathcal V_Q\setminus\mathcal C\).
Thus (29) gives a major cost (including replacement everywhere)
at most
\[
 M_d={\cal A}_{|P_d|}(\mathcal C\setminus\{1\})_{\rm up}
       +{\cal A}_2(\mathcal V_Q)_{\rm up}
       -{\cal A}_2(\mathcal C)_{\rm lo}+0.005 .            \tag{35}
\]
The quadratic subtraction in the minor estimate is made once,
using \(I_{2,\rm lo}\) separately.

On the tail select only \(q\le105\) of order at most 40.
For the lower quadratic replace the evaluations at \(a/q\)
by their full-period averages using orthogonal projection
as in Section 3 of `linnik-proof.md`. This also holds for
weighted averages: the projection of every \(e(a2^j/q)\) is the
same full-period vector. The cost of the Fourier shift
is at most \((2\pi^2/3)c^2\,(7/(6J))\sum_{q\in\mathcal C}1/\phi(q)\)
by the translation bound and \(\sum w_j4^j\le(7/12)4^L\).
This selected lower bound, less \(0.001+0.005\), suffices for
\(I_{2,\rm lo}\) on the tail: the selected Fourier tails cost at
most \(105\Delta(5)<0.001\) (or use the sum of the selected
reciprocal totients instead of 105).
For the upper high term, replace the weighted average by the
average of its \(J\) Fejér blocks. At \(a/q\) a full period
of those blocks has the same value as the full period of
\(e(a2^j/q)\). In either of the norms \( |z|\),
\(|(z-1/5)/(4/5)|\), the finite absolute value is at most
\(r+(1-r)(e_q-1)/J\) where \(r\) is the full-period modulus.
The changes from \(\beta\ne0\) are treated as in the finite
case. Every variable loss in these uniform bounds can be
bounded at \(L=120\), \(N=2^{120}/c\) by monotonicity.

## 5. The large-value and tail enclosures

On \(\mathfrak m=\mathbb T\setminus\mathfrak M\),
\[
 \int_{\mathfrak m}|P_d(z)|d\nu
 \le h(C_{\rm pair}-I_{2,\rm lo})
    +\int_{\mathfrak m\setminus\mathfrak D}
                   (|P_d(z)|-h|z|^2)_+d\nu
    +\nu(\mathfrak D\setminus\mathfrak M).                 \tag{36}
\]
The last term is bounded by (30) without applying any quadratic
discount to that part of the positive-part integral.

For each of 28 rational directions \(u_m\) (using the directions
and weights of the pinned v3 calculation) and fixed \(t>0\),
the directed exponential moment of \(Jz\) is bounded using
the binary transfer in Section 4 of `linnik-proof.md`, now
with successive exponent weights \(1/3,2/3,1,\ldots,1,2/3,1/3\)
and 10-bit windows. At each state the two successor weights
are \(\exp(t w_j C_m)/2\), with \(C_m\) a cosine upper bound
on that window. The code uses rational endpoints, the linear
interpolation error \(4\pi^2\,2^{-20}/8\), and integer weights
rescaled with upward rounding. It starts with a uniform state.
On \(\mathbb T\setminus\mathfrak D\) a run of 32 equal bits
starting at the first bit of any of the windows \(1\le j\le40\)
is impossible: it would put \(\alpha\) within \(2^{-32-j}\)
of a fraction with denominator dividing \(2^j\). On the early
slabs we therefore remove each path when its run of
\(32-10+1\) equal extreme states first begins at a window
index at most 40. Initial and final weights are included.

On a cell with upper endpoint \(N_u\), set
\({\cal B}=13\sqrt{N_u}(\log N_u)^2\) for use in (28).
For layer \(s_i=-43/10+6i/25\), \(0\le i<52\), a directional
cap is obtained by taking the minimum over the verified \(t>0\)
of \((\log{\cal J}_m(t)+\log{\cal B}+s_i-\log w_m')/(tJ)\),
where \({\cal J}_m(t)\) is the transfer bound and the \(w_m'\)
are the given direction weights of sum 1. The ceilings are
rounded upward and made nested, and a ceiling of 1 has
empty failure event. By Markov and a union bound the measure
of points failing the \(i\)-th polygon on
\(\mathbb T\setminus\mathfrak D\) is \(\le e^{-s_i}/{\cal B}\).
The verifier also intersects the polygon with the rational
supporting half-planes of the known disk in these directions.
No genuine \(z\) is lost in this intersection.

Let \(r_i\) be the squared-radius upper bound of the polygon
capped globally at 1, and \(h_i\) the upper bound on \(|Q_d|\).
For the latter use the maximum modulus principle on the entire
rational polygon, splitting each edge into 12 subsegments.
On each subsegment multiply the separate endpoint upper bounds
for \(|z|^{10-d}\) and \(|(z-1/5)/(4/5)|^d\).
In the code the squared radii are rounded upward with common
denominator \(2^{44}\) before taking the integer powers.
The disk bound \(h_i\le1\) may be applied to the final maximum
for genuine \(z\), not to the individual edge radii before
the maximum principle is used. Given \(h\ge h_k\) for a starting
layer \(k\), take \(E_i\) to be the nondecreasing upper envelope
of \(r_i(h_i-h)_+\) for \(i\ge k\), with \(E_k=0\) and terminal
value at least \((1-h)_+\). If \(h_k>1\), take \(h=1\);
the positive part then vanishes identically. The exceptional
integral in (36) is at most
\[
 X_d=\sum_{i=k}^{51}(E_{i+1}-E_i)e^{-s_i}.                 \tag{37}
\]
This is summation by parts using (28) and the verified layer
measures.

For \(L\ge120\) the transfer is pure. Let \(A\) be one body matrix
and \(F_1,F_2\) its beginning or ending weight matrices with \(1/3\)
and \(2/3\). The moment is bounded by the average of
\(F_1F_2 A^{L-4}F_2F_1 {\bf1}\).
Starting with an upper vector for the body expression at
\(L_*=120\), the verifier uses a positive comparison vector \(v\)
and \(\lambda\ge\max_i(Av)_i/v_i\). This gives a moment upper
bound \(C_{\rm CW}\lambda^{L-L_*}\); \(C_{\rm CW}\) is obtained
by comparing the body vector to \(v\) and applying the first
two weight matrices. At \(L_*\) each cap is also enlarged
to at least \((\log g_*+\log\lambda)/t\) if below 1, where
\[
 g_*=\sqrt2\left(1+\frac{\log2}{\log N_{u,*}}\right)^2,
 \qquad N_{u,*}=\left\lceil2^{L_*+1}/c\right\rceil .
\]
For the tail use \(N_{u,L}=2^{L-L_*}N_{u,*}\), which is at
least the upper endpoint \(2^{L+1}/c\). Then
\({\cal B}_{L+1}/{\cal B}_L\le g_*\) for
\({\cal B}_L=13\sqrt{N_{u,L}}(\log N_{u,L})^2\).
Thus (37) at \(L_*\) bounds the entire infinite tail. The cost
in (27) also decreases for this slab upper logarithm, because
\(\log N_{u,L}/J\) decreases and \(k\ge2\).

## 6. Final budget

The full model coefficient at the two principal centers
\(0,1/2\) is the expectation of \(P_d(z(\beta))\) against the
probability measure \(|V_N(\beta)|^2 d\beta/E_2\) on \(\mathbb R\).
This uses \(V_N(\beta)^2e(-N\beta)=|V_N(\beta)|^2\),
parity of \(N\), and the half-periodicity of \(z\).
Let \(c_*\) be an upper bound for \(2^L/N\) on the cell.
On \(\mathcal B\), \(|P_d''(z)|\le P_d''(1)\).
Taylor's formula about 1 shows that the real part of this
principal-center model is at least \(1-S_d\), where
\[
 S_d=\pi^2c_*^2\left[
                  \frac{7P_d'(1)}{18J}
                  +\frac{49P_d''(1)}{54J^2}\right].
\]
In fact \(\mathbb E (2\pi\beta)^2=4\pi^2/(3N^2)\) by Plancherel,
\(1-\Re e(\beta 2^j)\le(2\pi\beta 2^j)^2/2\), and
\(|1-z|\le2\pi|\beta|\sum w_j2^j/J\).
Now use the bounds \( (7/12)4^L\) and \((7/6)2^L\) for
the two weighted power sums. Truncating the two actual principal
arcs costs \(\Delta(5)<10^{-5}\).

Combining (26)–(37), the positive gap needed to contradict (27)
is at least \(1\) minus the following budget:
\[
 M_d + S_d +10^{-5}+U_d^{\rm small}
     +h(C_{\rm pair}^{\rm up}-I_{2,\rm lo})+X_d
     +\mathbf1_{L<90}\,0.006 .                             \tag{38}
\]
The verifier searches the three \(d\)'s and the starting layers
on every finite cell, and uses the uniform envelopes above on
the tail. The finite slabs are \(71\le L\le119\): divide each slab
into four equal-width cells in \(N\) through 77, two through 89,
and one thereafter. The consecutive integer cuts are
\(\max(H+1,\lceil(1+j/n)2^L/c\rceil)\) for \(0\le j\le n\);
the cells are half-open. In the density and short-shift loss
use \(\log N_u\), in the sieve remainder use \(N_l^{-1/2},N_l^{-1}\),
and in the principal-center shift loss use \(c_*=2^L/N_l\).
The products of these nonnegative factors therefore bound
their actual values at every integer in the cell.
This is a GRH estimate of the coefficient needed by the original
twelve-power reduction.

For example, the outward-rounded budgets are \(0.918022\) on
the first slab \(L=71\), \(0.813349\) at the last slab with
extra dyadic neighborhoods (\(L=89\)), and \(0.971755\) at the
first pure transfer slab (\(L=90\)). Each budget includes the
unsplittable cost in (27).

The complete outward-rounded run gives:

| Range | Uniform upper bound in (38) | Lower bound on the gap |
|---|---:|---:|
| \(71\le L\le119\) (worst at \(L=90\)) | 0.971755 | 0.028245 |
| \(L\ge120\) | 0.812380 | 0.187620 |

Consequently (26) is strictly greater than the no-representation
upper bound (27) for every even \(N>H\), proving the high-range
statement from Dirichlet GRH. The finite arithmetic bridge uses only the published
binary verification through \(B=4\cdot10^{18}\). For even
\(28\le N\le B+24\) use twelve copies of 2. For
\(B+24<N\le H\), take \(m=\lceil(N-B)/2^{61}\rceil\).
Then \(N-m2^{61}\) is even and in \([4,B]\), and
\(1\le m\le2^{13}-2\) implies that the binary expansion of
\(m\) has at most 12 ones. The shift by 61 gives room to split
the resulting powers of two to length 12. For \(4\le N<28\)
the verified binary result suffices with an empty sum.
