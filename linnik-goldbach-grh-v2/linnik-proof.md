# Computational supplement: eighteen and seventeen powers

This supplement specifies the explicit constants, modulus cutoffs,
and interval calculations for the eighteen- and seventeen-power
estimates in the [paper](paper/linnik-en.pdf). The analytic input
is Dirichlet GRH. The computation is implemented in
[`verify_linnik.py`](verify_linnik.py), with recorded output in
[`data/verify_linnik.out`](data/verify_linnik.out).

Use the notation of [arXiv:2611.38910v1](https://arxiv.org/html/2611.38910v1). In
particular,
\[
 w(t)=\sin^2(\pi t)\mathbf 1_{[0,1]}(t),\quad w_N(x)=w(x/N),
 \quad E_2=3N/8,\quad L=\lfloor\log_2(N/8)\rfloor,\quad
 z(\alpha)=L^{-1}\sum_{j=1}^L e(2^j\alpha).
\]
Write \(T=T_N=\sum_p(\log p)w_N(p)e(p\alpha)\) and
\(d\nu=|T|^2\,d\alpha/(2E_2)\). The eighteenth moment below is the paper's
\(m_9=\int_{\mathbb T}|z|^{18}\,d\nu\), with the same weight and the same
range of binary exponents.

Let \(H_r=4\cdot10^{18}+(2^{r+1}-2)2^{61}\). Except where indicated the
estimates are proved for \(N>H_{17}\), so \(L\ge75\); for the stated
eighteenth moment we use \(L\ge76\), or equivalently \(N\ge2^{79}\).
Write \(\ell=\log N\); throughout, \(\ell>54.75\).

## 1. Weighted prime sums

### 1.1 Explicit formula and a zero-counting bound

For a character \(\chi\bmod q\) induced by the primitive \(\chi^*\), put
\[
 F_\chi(f)=\sum_p(\log p)\chi(p)f(p/N),\qquad
 \mathcal W_f(s)=\int_0^1 f(t)t^{s-1}\,dt .
\]
We use \(f=w(t)e^{ivt}\), \(v\in\mathbb R\), or \(f=g_\delta(t)=w(t)w(t+\delta)\),
\(0\le\delta\le1/8\) (in the latter case put \(v=0\)). The explicit formula
in the form used here is
\[
 F_\chi(f)=\mathbf 1_{\chi=\chi_0}\,N\mathcal W_f(1)
   -\sum_{\rho\text{ of }\chi^*}N^\rho\mathcal W_f(\rho)+R_\chi(f),
 \tag{1}
\]
where, with \(U=|v|+7\),
\[
 |R_\chi(f)|\le 1.4262\sqrt N+\log q+2+
 \frac{U}{\pi\sqrt N}\{4(\log(q(U+3))+20)+1\}.                 \tag{2}
\]
Indeed, apply Mellin inversion to \(-L'/L(s,\chi^*)\) and move to
\(\Re s=-1/2\). The weights are \(C^1\), piecewise \(C^2\), are \(O(t^2)\)
at zero, and vanish together with their first derivatives at the upper
endpoint of their support. Two integrations by parts give \(O_{f}( (1+|\Im
s|)^{-2})\) throughout the strip used. One may take the horizontal sides
at heights a distance \(\gg_q1/\log |t|\) from every zero ordinate:
the counts in intervals of fixed length are \(O_q(\log |t|)\) by the
zero count below. The logarithmic derivative is then \(O_q(\log^2|t|)\)
on these sides, by the Hadamard partial fractions, subtracting the
logarithmic derivative at \(2+it\) to make the distant-zero sum
absolutely convergent. Thus the horizontal integrals vanish. Besides
the pole at \(1\) and the nontrivial zeros, only the possible simple
trivial zero at \(0\) is crossed, costing at most \(\int_0^1 w(t)/t\,dt<2\).
The passage from the primitive Mangoldt sum to \(F_\chi\) costs at most
\(1.4262\sqrt N+\log q\), by Rosser–Schoenfeld, Theorem 13, and
\(\sum_{p\mid q}\log p\le\log q\).

For completeness, on the new line the functional equation gives
\(|L'/L(-1/2+it,\chi^*)|\le\log(q(|t|+3))+20\). To see the constant,
use \(\sum_{n\ge2}(\log n)n^{-3/2}<5\) on the reflected line, and the
digamma bound
\[
 |\psi(b+iy)|\le \log(|b+iy|+1)+7 \quad (b\ge1/4)
\]
at the gamma arguments after shifting the argument \(-1/4+it/2\) to
\(3/4+it/2\) if necessary. The shift costs at most \(4\). The digamma
bound follows from
\(\psi(z)=\log z-1/(2z)-\int_0^\infty
(1/(e^x-1)-1/x+1/2)e^{-zx}\,dx\), whose parenthesis lies between
\(0\) and \(1/2\). In the functional equation the two digamma bounds
have coefficients \(1/2\), and the remaining conductor term
\(|\log(q^*/\pi)|\) is \(\le\log q+\log\pi\).
On \(\Re s=-1/2\) the weight has
\[
 |\mathcal W_f(s)|\le\min(3,U^2/|\Im s|^2).
\]
For the first bound use \(w(t)\le\min(\pi^2t^2,1)\); for the second
use \(\int_0^1 t^{1/2}|f''(t)|\,dt\le U^2\).
In the product case \(|g_\delta''|\le6\pi^2\) on each piece. Splitting
the line integral at \(U\) and using
\(\log(t+3)\le\log(U+3)+\log(t/U)\) above \(U\) gives (2).

Set \(q_+=\max(3,q)\) and \(t_*=\max(t,5/7)\). For both signs of the
ordinate, with multiplicities and central zeros included, we use
\[
 N_{\chi^*}(t)\le
 \frac{t_*}{\pi}\log\frac{q_+t_*}{2\pi e}
       +0.247\log(q_+t_*)+6.894.                             \tag{3}
\]
For nonprincipal primitive characters this is [Bennett–Martin–O’Bryant–
Rechnitzer, Corollary 1.2](https://arxiv.org/html/2005.02989v1). For
\(\zeta\) use twice the Brent–Platt–Trudgian upper count
\(t(2\pi)^{-1}\log(t/(2\pi e))+7/8+0.28\log t\) for \(t\ge2\pi\)
(also recorded as the first bound in (13) of
[Dudek–Lee](https://arxiv.org/html/2612.01218v1#S2.Thmlemma1)).
The doubled bound is below (3) with \(q_+=3\).
The count is zero below \(2\pi\) by the same upper count at \(2\pi\)
and the absence of real zeros in \((0,1)\); the right side of (3)
is positive in this range.

### 1.2 An exponential kernel for the nontrivial zeros

For any \(s>0\), (3) gives
\[
 \sum_\gamma e^{-|\gamma|/s}\le
 B(q,s):=\frac{s}{\pi}\log\frac{q_+(2s+1)}{2\pi e}
      +(0.247+0.082/s)\log(q_+(2s+1))+6.894.                 \tag{4}
\]
In fact, integrate (3) against \(e^{-t/s}\,dt/s\) on \([0,\infty)\).
In its first term replace \(t_*\) by \(t\) at cost
\((25/(98\pi s))\log q_+\), and use \(\log t_*\le\log(t+1)\).
Jensen's inequality for the densities proportional to \(t e^{-t/s}\)
and \(e^{-t/s}\) gives means \(2s\) and \(s\), respectively. This
proves (4), including the integral to infinity.

Let \(\Phi(t)=e^{2t}w(t)\) and \(K(u)=|\widehat\Phi(u)|\), where
\(\widehat\Phi(u)=\int\Phi(t)e(-ut)\,dt\). Direct integration gives
\[
 K(u)=
 \frac{2\pi^2|e^{2-2\pi i u}-1|}
 {\prod_{j=-1}^1\sqrt{4+4\pi^2(u+j)^2}}.                    \tag{5}
\]
For \(f=w(t)e(N\beta t)\), Fourier inversion expresses
\(\mathcal W_f(\rho)\) as the integral against \(\widehat\Phi(u)\) of
\(\Gamma(\rho)(2-2\pi i(N\beta+u))^{-\rho}\).
Under GRH, write \(\rho=1/2+i\gamma\), \(s=\sqrt{1+\pi^2(N\beta+u)^2}\).
The modulus of this last kernel is at most
\(\sqrt{\pi/s}\,e^{-|\gamma|/s}\), since
\(|\Gamma(1/2+i\gamma)|=\sqrt{\pi/\cosh(\pi\gamma)}\) and
\(\arctan(1/x)\ge(1+x^2)^{-1/2}\) for \(x\ge0\).
For the sign of \(\gamma\) opposite the sign giving the slower decay,
one may instead use \(\sqrt{\pi/s}\,e^{-\pi|\gamma|/2}\).
When a character and its conjugate are averaged, their ordinates
are reflected, so the coefficient becomes
\[
 \frac{\sqrt\pi}{2\sqrt{s}}\bigl(B(q,s)+B(q,2/\pi)\bigr)
 \ \le\ \frac{\sqrt\pi}{2}
 \left(\frac{\sqrt s}{\pi}\log\frac{q_+(2s+1)}{2\pi e}
       +\frac{0.91\log(q_+(2s+1))+13.788}{\sqrt{s}}\right).
 \tag{6}
\]
This includes central zeros. Inequality (4) and the decay of (5) also
justify integration of the absolute zero-sum estimates.

For reduced \(a/q\), let \(\tau_a(\chi)=\sum_{r\bmod q}\overline{\chi(r)}e(ar/q)\).
Then the expansion of \(T(a/q+\beta)\) has terms
\(\phi(q)^{-1}\tau_a(\chi)F_\chi(w e(N\beta\,\cdot))\), plus the primes
dividing \(q\), which contribute at most \(\log q\) in absolute
value. Here
\[
 \frac1{\phi(q)}\sum_\chi|\tau_a(\chi)|\le\sqrt q,\qquad
 |\tau_a(\chi)|=|\tau_a(\bar\chi)|,\qquad
 \sum_{a\bmod q}\left|\frac1{\phi(q)}\sum_\chi\tau_a(\chi)b_\chi\right|^2
    =\frac q{\phi(q)}\sum_\chi|b_\chi|^2.                     \tag{7}
\]
The first and third follow from character and additive orthogonality;
the middle one follows by replacing \(a\) by \(-a\) in the conjugate
Gauss sum. In particular (6) applies inside the pointwise estimate.
The main term for reduced \(a/q\) is
\[
 M_{q}(\beta)=\frac{\mu(q)}{\phi(q)} V_N(\beta),\qquad
 V_N(\beta)=\int_{\mathbb R}w_N(t)e(t\beta)\,dt.              \tag{8}
\]

### 1.3 Ordinary major arcs and the two prime-sum bounds

Set \(Q^*=N^{1/4}/8\), \(Q=\lfloor Q^*\rfloor\), and
\(D_r=3+(N^{1/4}/r)^{1/3}\). Use the arcs
\[
 |N\beta|\le D_r,\qquad \alpha=a/r+\beta
   \quad\text{or}\quad a/r+1/2+\beta,\qquad
 r\le Q,\ r\text{ odd squarefree},\quad (a,r)=1.
 \tag{9}
\]
These arcs are disjoint on \(\mathbb T\): their distinct centers have
separation at least \(1/(2Q)^2\), whereas the sum of two widths is at
most \(2D_1/N\). Write \(\mathfrak M\) for their union, \(\mathfrak m\)
for its complement, and \(M\) for (8) with the actual denominator
on \(\mathfrak M\).

**Minor arcs.** Dirichlet approximation supplies \(q\le\lfloor\sqrt N\rfloor\)
and \(|N\beta|\le b\sqrt N/q\) with \(b=1.000001\).
Write \(x=q/\sqrt N\). For \(u\ge0\) define
\[
 S(u)=\sqrt{1+\pi^2(b+u)^2},\quad F(u)=3(2S(u)+1),\quad
 A(u)=\pi^{-1}\left(\tfrac12+\frac{\log F(u)-\log(2\pi e)}{54}\right),
 \quad C(u)=0.91\left(\tfrac12+\frac{\log F(u)}{54}\right)+\frac{13.788}{54}.
\]
For either sign of the convolution variable of absolute value \(u\),
\(1\le s\le\sqrt{1+\pi^2(b/x+u)^2}\) and
\(q_+(2s+1)\le\sqrt N F(u)\).
Multiply (6) by \(\sqrt{x}/\ell\). The resulting expression is at most
\[
 H(u)=\frac{\sqrt\pi}{2}\max\{A(u)+C(u),
                     \ A(u)\sqrt{S(u)}+C(u)/\sqrt{S(u)}\}.
 \tag{10}
\]
Indeed the bound for fixed \(x\) is convex as a function of \(\sqrt{s}\),
so only the two endpoints in \(s\) are needed. At the upper endpoint
both \(\sqrt{x\,s}\) and \(\sqrt{x/s}\) are increasing in \(x\le1\).
The enclosure \(2\int_0^\infty K(u)H(u)\,du<2.725\) is described below.
It bounds the nontrivial-zero contribution to \(T\), divided by
\(N^{3/4}\ell\).

If \(\mu(q)\ne0\), let \(r\) be its odd part, so \(\phi(q)=\phi(r)\).
We have \(|V_N(\beta)|\le N/2\) and, for \(|N\beta|>1\),
\[
 |V_N(\beta)|\le
 \frac{N}{2\pi |N\beta|\,|(N\beta)^2-1|}.                   \tag{11}
\]
For \(r\le Q\) on \(\mathfrak m\) one has \(|N\beta|>D_r\), so (11) gives
at most \(N^{3/4}(r/\phi(r))/(2\pi)\) for the pole. For \(r>Q\)
use \(|V_N|\le N/2\). In both cases the elementary estimate
\[
 \frac r{\phi(r)}\le\sqrt{1+2\log r/\log3}
\]
suffices: the \(j\)-th distinct prime factor of the odd \(r\) is at
least \(2j+1\), so its ratio \(p/(p-1)\) is at most
\(\sqrt{(2j+1)/(2j-1)}\), and there are at most \(\log r/\log3\)
such factors. Dividing this majorant by \(r\) gives a decreasing
function for \(r\ge1\). Evaluating it at \(Q^*\) for \(r>Q\), and
using \(r\le\sqrt N\) for \(r\le Q\), the normalized pole bounds are
at most \(4\sqrt{1+\ell/(2\log3)}/\ell\) and
\(\sqrt{1+\ell/\log3}/(2\pi\ell)\), respectively, both \(<0.38\).
For the terms (2), use \(|v|\le2\pi b\sqrt N/q\),
\(q(U+3)<17\sqrt N\), and \(\sqrt q\,U/\sqrt N<6.285\);
the vertical line then costs at most \(8\ell\) after multiplication
by \(\sqrt q\). Together with the other terms of (2) and the omitted
primes dividing \(q\), the error after division by \(N^{3/4}\ell\)
is \(<0.03\). Consequently
\[
 \sup_{\alpha\in\mathfrak m}\frac{|T(\alpha)|^2}{2E_2}
   \le 14\sqrt N\,\ell^2.                                  \tag{12}
\]

**Major arcs.** For \(q=r\) or \(2r\) in (9), (4) without conjugate
averaging bounds the normalized zero contribution per character by
\(2\int_0^\infty K(u)H_M(u)\,du<1.76\), where the normalization is
\(\sqrt{N D_r}\ell\), and
\[
 H_M(u)=\sqrt\pi\left[
 \left(\pi^{-1}\sqrt{3.35+0.63u}+\frac{0.33}{\sqrt5}\right)
       \left(\tfrac14+\frac{\log(26+5u)}{54}\right)
 +\frac{7}{54\sqrt5}\right].
 \tag{13}
\]
Here \(D_r\ge5\), \(s\le1+\pi(D_r+u)\) and
\(q_+(2s+1)\le N^{1/4}(26+5u)\), since
\(q\le N^{1/4}/4\) and \(qD_r\le5N^{1/4}/4\).
In (4) we drop the negative \(-\log(2\pi e)\) in the main logarithm
and use \(0.247+0.082/s\le0.33\).
Including (2) and the primes dividing \(q\), (7) and the triangle
inequality in the Euclidean norm over \(a\) give
\[
 \sum_{a\bmod q}^{*}|T(a/q+\beta)-M_q(\beta)|^2
    \le qN(3\sqrt{D_r}\ell)^2 .
\]
In fact \(qD_r\le5N^{1/4}/4<b\sqrt N\), so the same vertical bound as
on the minor arcs applies to (2). The remainder (2) and the extra
\(\log q\) together cost less than \(\sqrt{N D_r}\ell\) per character
in this inequality.
Summing the two widths for \(r,2r\) yields
\[
 R:=\frac{1}{2E_2}\int_{\mathfrak M}|T-M|^2
 \le \frac{72\ell^2}{N}\sum_{\substack{r\le Q\\r\ {\rm odd}}} rD_r^2
 \le 14.1\,\ell^2 N^{-1/2}.
 \tag{14}
\]
The last bound uses that \(rD_r^2\) increases to \(25Q^*\) at \(Q^*\)
and that the number of odd \(r\)'s is at most \((Q^*+1)/2\).
By Plancherel and the totient sum estimate (19) below,
\(\frac1{2E_2}\int_{\mathfrak M}|M|^2\le\ell/8+1.5\).
Thus both density replacement errors satisfy
\[
 \frac1{2E_2}\int_{\mathfrak M}\bigl||T|^2-|M|^2\bigr|,\quad
 \frac1{2E_2}\int_{\mathfrak M}|T^2-M^2|
 \quad\le\quad 2\sqrt{(\ell/8+1.5)R}+R <0.002.             \tag{15}
\]
For the last inequality use \(\ell\ge54.75\), with all the terms
decreasing after replacing \(N\) by \(e^\ell\).

**Numerical integrals in (10) and (13).** The verifier partitions
\([0,32]\) into cells of width \(1/128\). It bounds the numerator
in (5) with a lower cosine bound from the midpoint and its \(2\pi\)
Lipschitz constant, and bounds the denominator by the distances of
the cell from \(0,1,-1\). The envelopes (10) and (13) use the right
endpoint of a cell for the increasing factors; in (10) this means
first increasing \(A,C\), then maximizing over \(1\le s\le S(u_{\rm hi})\).
Beyond \(32\), \(K(u)\le3/(4u^3)\) and each of (10),(13) is bounded by
\(2+2\sqrt u+u/5\) (use \(S(u)\le4u\) and
\(\log(25u)\le2\sqrt u\)). The two-sided integral added for this tail
is \( \frac32(32^{-2}+\frac43\,32^{-3/2}+\frac15\,32^{-1})\).
The resulting upper bounds are \(2.724178\) and \(1.751941\).

## 2. A weighted prime-pair bound

For the unmodulated product \(g_\delta\) in (1) we have
\[
 |\mathcal W_{g_\delta}(1/2+it)|\le\min(1.1,24/t^2)
                              \le\min(1.1,27.5/t^2).
\]
The first bound uses \(\int_0^1 t^{-1/2}w(t)\,dt\le
2-8/(5\sqrt\pi)<1.1\), and the \(24\) follows by two integrations by
parts with \(\int_0^1t^{3/2}|g_\delta''(t)|\,dt\le(12/5)\pi^2<24\).
Integrate (3) against \(55t^{-3}\,dt\) for \(t\ge5\) to obtain a
zero-sum bound \(3.78\log(q_+)+8\). Adding (2) and applying character
orthogonality proves
\[
 \left|\sum_{p\equiv a\bmod q}(\log p)g_\delta(p/N)
      - \frac{N}{\phi(q)}\int_0^1g_\delta\right|
 \le \sqrt N(3.78\log(q_+)+10)\qquad
 ((a,q)=1,\ q\le N^{2/5}/16).                             \tag{16}
\]
For \(q\le z_0^2\), \(z_0=\lfloor N^{1/5}/4\rfloor\), the error
in (16) is at most \(1.512\ell\sqrt N\).

Put \(C_0=\prod_{p>2}(1-(p-1)^{-2})\), and for an even \(d\ne0\) let
\(\mathfrak S_*(d)=C_0\prod_{p\mid d,\ p>2}(p-1)/(p-2)\).
This is half the usual prime-pair singular series. Write
\(W(d)=E_2^{-1}\int w_N(t)w_N(t+d)\,dt\), which lies in \([0,1]\).
The average of \(\mathfrak S_*(2^i-2^j)W(2^i-2^j)\) over the
off-diagonal \(1\le i,j\le L\), normalized by \(L^2\), is \(<1.279\).
Indeed for odd squarefree \(d\) the proportion of off-diagonal
pairs with \(d\mid 2^i-2^j\) is at most \(1/\operatorname{ord}_d(2)\);
for fixed \(i\), at most \(\lceil L/\operatorname{ord}_d(2)\rceil-1\)
other exponents are eligible. Expand the product for \(\mathfrak S_*\)
and apply the [Pintz bound quoted by Platt–Trudgian](https://arxiv.org/html/1404.5669v2#S1),
\(C_0 R_0<1.279\) and \(R_0<1.93656\), where
\[
 R_0=\sum_{d\ {\rm odd\,squarefree}}\frac{1}
        {\operatorname{ord}_d(2)\prod_{p\mid d}(p-2)} .
\]
Take the order of \(2\bmod1\) to be 1.

For \(h>0\) an even difference of two of the powers, use the
Selberg square \((\sum_{d\mid p+h}\lambda_d)^2\) with \(\lambda_1=1\) and
support on squarefree \(d<z_0\) coprime to \(2h\). Write
\(g(d)=\prod_{p\mid d}(p-2)^{-1}\) on that support,
\(G_h(z_0)=\sum g(d)\). The quadratic main term is \(1/G_h(z_0)\)
and \(|\lambda_d|\le1\) for the choice used here. To verify both facts,
put \(f(d)=1/\phi(d)\) there. The quadratic form
\(\sum\lambda_d\lambda_e f([d,e])\) equals
\(\sum g(r)y_r^2\) with \(g(r)y_r=\sum_{r\mid d}\lambda_df(d)\).
Then choose \(y_r=\mu(r)/G_h(z_0)\). Inversion gives
\(\lambda_1=1\) and \(\lambda_d f(d)=\mu(d)g(d)G_{hd}(z_0/d)/G_h(z_0)\).
The bound on the weights follows by restricting the sum defining
\(G_h(z_0)\) to products of a divisor of \(d\) and a number in
\(G_{hd}(z_0/d)\), since \(\sum_{e\mid d}g(e)=g(d)/f(d)\).
Also \(1/G_h(z_0)\le G_1(z_0)^{-1}\mathfrak S_*(h)/C_0\), by
factoring the primes of \(h\) out of the sum for \(G_1\).

The main term in the upper bound for the weighted prime-pair sum is
therefore at most \(\ell E_2 W(h)/G_h(z_0)\): apply (16) with
\(\delta=h/N\), \(a=-h\bmod[d,e]\), and majorize
\(\log(p+h)\) by \(\ell\). The correction for prime \(p+h<z_0\)
is at most \(z_0\ell^2\). In the remainder of (16) the number of
eligible \(d\)'s is at most \(0.419z_0\), by excluding even numbers
and multiples of \(9,25,49\) (inclusion–exclusion costs at most
eight in the count, and \(z_0\ge14263\)).

Here is an elementary lower bound sufficient at every \(z_0\):
\[
 G_1(z_0)\ \ge\ \frac{128}{175}\left(\frac{\ell}{5}-0.16\right).
\]
Factor out the primes \(3,5,7\). For each \(r\mid105\) use
\(\sum_{(n,210)=1;\ n<z_0/r}1/n\) as a lower bound for the remaining
sum (group the integers by their radical, with
\(1/\phi(d)\le g(d)\)). Inclusion–exclusion gives for that harmonic
sum at argument \(x=z_0/r\) the lower bound
\(\frac{\phi(210)}{210}(\log x+\gamma+\sum_{p\mid210}\log p/(p-1))-16/x\).
This follows from
\(\left|\sum_{n<y}1/n-\log y-\gamma\right|\le1/y\) for \(y\ge1/2\).
On multiplying by \(g(r)\) and summing, the odd-prime log terms
cancel; the result is
\(\frac{128}{175}(\log z_0+\gamma+\log2)-409.6/z_0\).
Use \(\log z_0\ge\ell/5-\log4-1/14263\) and \(\gamma>0.5772\).

Combining these bounds, the full quadratic moment satisfies
\[
 C_{\rm pair}=\int_{\mathbb T}|z|^2\,d\nu
 \le \frac{1.279\,\ell}{1.3197\,(128/175)(\ell/5-0.16)}
   +\frac{4}{3}\frac{0.419^2}{16}\,1.512\,\ell^2 e^{-\ell/10}
   +\tfrac13\ell^2 e^{-4\ell/5}+0.366
 < 7.37.                                                   \tag{17}
\]
The \(0.366\) bounds the diagonal
\((2E_2 L)^{-1}\sum_p(\log p)^2w_N(p)^2\), by (16) at \(q=1\),
\(\delta=0\), and \(\ell/L<(L+4)\log 2/L\) for \(L\ge75\).
The verifier checks \(2C_0>1.3197\) using the product through 5000
and \(\sum_{n>5000}(n-1)^{-2}\le1/4999\).
All \(\ell\)-dependent terms on the right of (17) decrease for
\(\ell\ge54.75\).

For a smaller finite-cell upper bound, put
\(a_s=(L-s)/L^2\) for \(0\le s<L\), and write
\(G_s=G_{2^s-1}(z_0)\),
\(D_s=\sum_{d\in\mathcal D_{2^s-1}}d\,g(d)\).
The admissible sieve indices in the shift \(2^{j+s}-2^j\)
only depend on \(s\), because the factor \(2^j\) is coprime to
every odd \(d\). The exact sieve norm is \(D_s/G_s\):
in the inversion formula for \(|\lambda_d|\), group the terms
by \(u=dv\). The resulting numerator at \(u\) is
\(g(u)\sum_{d\mid u}\phi(d)=u g(u)\).

For this calculation (16) is valid up to \(q\le\sqrt N\).
In the product-weight case \(U=7\), and (2) is below \(2\sqrt N\)
also for that range of \(q\); the zero contribution is unchanged.
Thus \(z_0^4\le N_l\) suffices for all least common multiple
moduli on the cell \([N_l,N_u)\). The pair bound is
\[
 C_{\rm pair}\le
 \log N_u\left(\frac{a_0}{2}+\sum_{s=1}^{L-1}\frac{a_s}{G_s}
 +\frac{8(3.78\log(z_0^2)+10)}{3\sqrt{N_l}}
             \sum_{s=1}^{L-1}a_s(D_s/G_s)^2\right)
 +\frac{4z_0(\log N_u)^2}{3N_l}+10^{-6}.                    \tag{17a}
\]
The factor \(8/3\) follows from \(E_2=3N/8\); the two signs of
the off-diagonal shift cancel the \(2\) in \(2E_2\).
The \(10^{-6}\) covers the prime sum error on the diagonal:
after normalization it is no larger than
\((\ell/(2L))(8/3)(3.78\log3+10)N^{-1/2}\).
Each term in (17a) is bounded independently in its nonnegative
factors. For example \((\log N)/\sqrt N\) is bounded by
\((\log N_u)/\sqrt{N_l}\). No monotonicity of their sum is needed.
In the finite calculation we take the minimum of (17) and the
available sieve levels \(44000,64000,80000,100000\) for \(L\le80\),
or \(80000,100000,160000\) thereafter. For \(L\ge120\) evaluate
the decreasing terms in (17) at \(\ell=123\log2\), and use
\(\ell/L\le(124/120)\log2\) for the diagonal. This gives the
uniform tail bound \(C_{\rm pair}\le7.077882\).

## 3. Major-arc arithmetic and the subtraction

For a set of odd squarefree moduli \(\mathcal V\), define the full
model moments
\[
 A_j(\mathcal V)=\sum_{q\in\mathcal V}\frac1{\phi(q)^2 E_2}
 \sum_{a\bmod q}^{*}\int_{\mathbb R}|V_N(\beta)|^2
                            |z(a/q+\beta)|^j\,d\beta.
\]
The factor \(E_2^{-1}\) counts both twins, since \(z\) is
\(1/2\)-periodic and the pole coefficients at \(q,2q\) have equal
modulus. Let \(\mathcal V\) consist of odd squarefree \(q\le Q\), and
\(\mathcal C\subset\mathcal V\) of those \(q\le105\) with order
\(\operatorname{ord}_q(2)\le40\), including \(q=1\).

Expanding the square, using \(|V_N|^2\) to form the autocorrelation,
gives
\[
 A_2(\mathcal V)=\frac1L\sum_{q\in\mathcal V}\frac1{\phi(q)}
 +\frac1{L^2}\sum_{i\ne j} W(2^i-2^j)
            \sum_{q\in\mathcal V}\frac{c_q(2^i-2^j)}{\phi(q)^2}
 \le D+1.279+\tau,                                         \tag{18}
\]
where \(D=L^{-1}\sum_{q\in\mathcal V}1/\phi(q)\).
For \(h\ne0\), the full odd Ramanujan series is
\(\mathfrak S_*(h)\) by the Euler product. Its tail is bounded
in absolute value before averaging. Indeed, for squarefree \(q=db\)
with \(d=(q,h)\), \(|c_q(h)|=\phi(d)\), so the average of the tail
is bounded by
\[
 \tau\le\sum_{d\ {\rm odd\,sqfree}}
  \frac{1}{\operatorname{ord}_d(2)\phi(d)}
  \sum_{\substack{b>110217/d\\b\ {\rm odd\,sqfree}}}\frac1{\phi(b)^2}.
\]
Here \(Q\ge110217\) throughout. For \(d\le2000\) subtract the
exact prefix through \(\min(5000,\lfloor110217/d\rfloor)\) from the
Euler-product upper bound
\(\prod_{2<p\le5000}(1+(p-1)^{-2})e^{1/4999}\).
For \(d>2000\) use the remainder in \(R_0<1.93656\), since
\(\phi(d)\ge\prod_{p\mid d}(p-2)\). This gives \(\tau<0.015075\).

The diagonal estimate used in (15) and (18) is
\[
 \sum_{q\in\mathcal V}\frac1{\phi(q)}\le\tfrac12\log Q+1.5,
 \qquad D\le \frac{\log2}{8}+\frac{1.5-\log2}{L}.             \tag{19}
\]
To prove it, convolve the sequence \(1_{n\ {\rm odd}}/n\) with \(b(n)\),
multiplicative on odd \(n\), where \(b(p)=1/[p(p-1)]\),
\(b(p^2)=-b(p)\), \(b(p^k)=0\) for \(k>2\). This gives
\(\mu^2(q)/\phi(q)\) for odd \(q\).
The odd harmonic sum is \(\frac12\log x+c+O^*(2/x)\) for \(x\ge1\),
\(c=(\gamma+\log2)/2<0.64\), where \(O^*(v)\) means an error
of absolute value at most \(v\). In the convolution the extended
logarithmic main term is \(\frac12\log Q+c+
 \frac12\sum_{p>2}\log p/[p(p-1)]\), because \(\sum b(n)=1\).
The prime log sum is \(<0.71\), by bounding it by
\(\frac32\sum_{n\ge3,\ n\ {\rm odd}}(\log n)/n^2\) and an integral.
The error in extending the main term and using the harmonic estimate
is at most \(2Q^{-1/4}\sum_n |b(n)|n^{1/4}\): for \(n>Q\) use
\(\frac12|\log(Q/n)|+c\le 2(n/Q)^{1/4}\), and for \(n\le Q\)
use \(2n/Q\le2(n/Q)^{1/4}\). The last Euler product is \(<3.5\)
by using \(p^{1/4}+p^{1/2}\le2\sqrt p\) through 3000 and the tail
multiplier \(\exp(6/\sqrt{2999})\). Since \(Q\ge110217\), these
estimates prove (19).

### Lower quadratic mass of the selected arcs

At \(\beta=0\), the vector \((z(a/q))_{(a,q)=1}\) has orthogonal
projection onto the subspace fixed by \(a\mapsto2a\) equal to the
vector with a full-period average of \(e(a2^j/q)\) in each entry.
This follows because multiplication by 2 is a permutation and
the projection averages over its powers. Hence its squared norm
is at least the squared norm of the projected vector, which by
Ramanujan orthogonality is
\(\operatorname{ord}_q(2)^{-1}\sum_{j=0}^{\operatorname{ord}_q(2)-1}c_q(2^j-1)\).
Replacing the rational evaluations by their \(|V_N|^2\)-weighted
integrals costs at most
\(\pi^2(36L)^{-1}\sum_{q\in\mathcal C}1/\phi(q)\) in the sum over
\(\mathcal C\). Indeed
\[
 1-W(h)\le\frac{2\pi^2h^2}{3N^2}
\]
by the \(L^2\) translation bound on \(w_N\), and
\(\mathbb E(2^i-2^j)^2/N^2\le 1/(24L)\).
Use \(|c_q(h)|\le\phi(q)\) in each coefficient.

Write \(B_2\) for the resulting lower bound on \(A_2(\mathcal C)\).
The actual selected arcs miss at most
\(\Delta(5)\sum_{q\in\mathcal C}\phi(q)^{-1}\), with
\[
 \Delta(D)=\frac{4}{15\pi^2(1-D^{-2})^2 D^5}\quad(D>1).
\]
This follows by integrating (11); \(\Delta(D)\) bounds the
\(|V_N|^2/E_2\) mass for \(|N\beta|>D\).
By (15), therefore, \(I_2^{\mathfrak M}=\int_{\mathfrak M}|z|^2d\nu\)
is at least
\[
 B_2-\Delta(5)\sum_{q\in\mathcal C}1/\phi(q)-0.002.
 \tag{20}
\]

### Upper high moment of the major arcs

For \(q=1\), its full contribution to \(A_j(\mathcal C)\) is at
most \(1\). For each other \(q\in\mathcal C\) let \(d=\operatorname{ord}_q(2)\)
and \(r_a\) be the modulus of the full-period average at \(a/q\).
At \(\beta=0\), the modulus is at most \(r_a+(1-r_a)(d-1)/L\):
keep the full periods in the finite sum and bound the prefix by its
length. For \(|N\beta|\le2\) the additional change is at most \(\pi/L\)
by summing the perturbations of the \(L\) exponentials. Above
\(|N\beta|=2\) use the mass bound \(\Delta(2)\) and \(|z|\le1\).
Thus the verifier encloses \(A_j(\mathcal C)\) by \(1+B_j\), where
\[
 B_j=\sum_{q\in\mathcal C\setminus\{1\}}\left\{
 \frac1{\phi(q)^2}\sum_{a\bmod q}^{*}
 \min(1,r_a+(1-r_a)(d-1)/L+\pi/L)^j
 +\frac{\Delta(2)}{\phi(q)}\right\}.
\]
On every other major arc use \(|z|^j\le|z|^2\).
In particular, retaining the full remaining moment after the
quadratic subtraction, the upper bound for \(I_j^{\mathfrak M}\) is
\[
 U_j=1+B_j+(D+1.279+\tau-B_2)+0.002.                         \tag{21}
\]
The same \(U_j-1\) bounds the contribution from arcs other than those at \(0,1/2\)
in absolute value, **plus** the error for replacing \(T^2\) by \(M^2\)
on all of \(\mathfrak M\). Equations (20) and (21) are different
estimates: the former is a lower bound on the quadratic mass
subtracted, and the latter charges the full upper high moment
outside the selected moduli. No discount is used for that remainder.

## 4. Finite slabs and an infinite tail

For \(0\le h\le1\) the exact splitting gives
\[
 m_9 \le I_{18}^{\mathfrak M}
       +h(C_{\rm pair}-I_2^{\mathfrak M})
       +\int_{\mathfrak m}(|z|^{18}-h|z|^2)_+\,d\nu.         \tag{22}
\]
We use the same decomposition for the minor contribution with
\(|z|^{17}\). Here is the finite verification of the positive-part
integral and its extension to infinity.

For a rational unit direction \(u_m=(p_m,q_m)/r_m\)
from the verifier, let \(f_m(j)\) bound
\(\Re(\overline{u_m}e(x))\) on \([j/2^{10},(j+1)/2^{10}]\).
Use the larger endpoint value plus \(2\pi^2/(4\cdot2^{20})\),
capped at \(1\); this follows by linear interpolation and the second
derivative bound \(4\pi^2\).
For each fixed \(t>0\) in the verifier, let \(A\) have weight
\(\exp(tf_m(j))/2\) at the two successors \(2j,2j+1\bmod2^{10}\)
of state \(j\). Then
\[
 \int_{\mathbb T}\exp(t L\Re(\overline{u_m}z))\,d\alpha
      \le 2^{-10}{\bf 1}^{\mathsf T}A^L{\bf 1}.
 \tag{23}
\]
The states are successive 10-bit windows of the binary expansion,
with uniform initial state and one independent bit per transition.
The integral permits both signs of the imaginary part, with
conjugate directions giving identical expectations.

On a cell with upper endpoint \(N_u\), use
\(B=14\sqrt{N_u}(\log N_u)^2\) in (12), since both
\(\sqrt N\) and \(\log N\ge0\) are increasing in this range.
Use four cells of equal width in \(N\) for \(76\le L\le90\),
and two for \(91\le L<120\). The remaining part of \(L=75\)
is one cell from \(H_{17}+1\) to \(2^{79}\). In general the
cuts for a count \(n\) are
\(\max(N_{\rm first},\lceil (1+j/n)2^L/c\rceil)\), \(0\le j\le n\),
with \(c=1/8\). Each cut serves as the upper endpoint of one
half-open cell and the lower endpoint of the next.
The layers are indexed by \(s_i=-22/5+11i/50\), \(0\le i<54\).
Allocate probabilities with positive weights \(w_m\) of sum 1 as
in the verifier. For direction \(m\) put its cap at the minimum
over available \(t\) of
\[
 \frac{\log J+\log B_L+s_i-\log w_m}{tL},
\]
round upward to a multiple of \(10^{-5}\), cap at 1, and enlarge
if necessary for nesting. Here \(J\) is the upper bound in (23).
By the union bound, outside the resulting polygon the unweighted
measure is at most \(e^{-s_i}/B_L\); a cap of 1 has empty failure set.
Intersect the 16 half-planes with \([-1,1]^2\). If \(Y_i\) is the
maximum squared radius at its vertices, capped at 1, then \(Y_i\)
bounds \(|z|^2\) on that layer. This follows by convexity and
\(|z|\le1\). Set \(Y_{54}=1\).

Choose \(h\ge Y_k^{(j-2)/2}\) at a starting layer \(k\) so that
\(g(Y)=(Y^{j/2}-hY)_+\) vanishes on that polygon. This function
is nondecreasing on \([0,1]\). With (12), summation by parts gives
the upper bound
\[
 X_j\le\sum_{i=k}^{53}\bigl(g(Y_{i+1})-g(Y_i)\bigr)e^{-s_i}
 \tag{24}
\]
for the minor integral of the positive part. All vertex calculations
are rational; for odd \(j\) the square roots and the differences
in (24) are bounded in both directions.

For the infinite tail set \(L_*=120\). For each matrix choose the
positive vector \(v\) produced by the indicated iterations and use an
upper \(\lambda\) for \(\max_i(Av)_i/v_i\).
With \(C=(\max_i (A^{L_*}{\bf1})_i/v_i)\,2^{-10}\sum_i v_i\),
comparison gives \(J\le C\lambda^{L-L_*}\) for all \(L\ge L_*\).
For each direction and layer, enlarge the candidate cap at \(L_*\)
to at least
\[
 \frac{\log \lambda+\log g_*}{t},\qquad
 g_*=\sqrt2\left(\frac{L_*+5}{L_*+4}\right)^2 .
\]
This makes the product of the bound in (12) and the directional
failure probability nonincreasing with every step \(L\mapsto L+1\),
since \(B_{L+1}/B_L\le g_*\). Thus the same (24), with the same
caps and the same \(h\), works on the entire infinite tail.

For the finite cells the scalar calculation can be expressed as
\[
 \begin{aligned}
 C(x,y,v) &= c_0+x(A+B y)+C_1x^2v,\\
 \mathcal B(x,y,v)&=D+h(C(x,y,v)-I_{2,\rm lo})+S v^2+U x^2 ,
 \end{aligned}
\]
where \(x=\log N\), \(y=1/\sqrt N\), \(v=1/N\), and
\(h,A,B,C_1,S,U\) are nonnegative. The constant \(D\) absorbs
the fixed major contribution and the positive-part upper bound
for the chosen cell. In the sieve alternative \(c_0=10^{-6}\);
in the constant alternative \(c_0=7.37\) and \(A=B=C_1=0\).
Here \(S\) is the coefficient of the shift loss and \(U=0\) for
eighteen and seventeen powers. For twelve powers \(U\) accounts
for the short-shift bound. The Lean lemma
`CellProfile.atN_le_endpoints` proves the comparison to
\(\mathcal B(\log N_u,1/\sqrt{N_l},1/N_l)\).
The endpoint interval calculation gives one bound per cell;
`CellEnclosure.toSlab` combines these with the integer cut cover
and the row maxima. It also compares the tail majorant to its
first value via the step inequality.

The verifier uses exact integer/rational arithmetic and closed
Decimal intervals. A correctly rounded `ln`, `sqrt`, or `exp`
is enclosed with its adjacent representable values. Cosine uses
Taylor's formula on the reduced interval \([-\pi,\pi]\), with
explicit remainder, and \(\pi\) uses Machin's alternating
arctangent formula. The matrix products, row comparisons and
anchor are rounded upward on nonnegative inputs.

## 5. Conclusions

For \(N\ge2^{79}\), bound \(\varepsilon_N\) from above by
\[
 \varepsilon_L^+=\frac{2\pi^2}{3}\left(\frac{3}{16L}
           +\frac{9}{2L^2}\right)+10^{-8}.
\]
This dominates [equation (1.9)](https://arxiv.org/html/2611.38910v1#S1.E9)
since the remaining term decreases in \(N\).
The verifier evaluates \(U_{18}-1+h(C_{\rm pair}^{\rm up}-I_{2,\mathrm{lo}}^{\mathfrak M})
 +X_{18}+4\varepsilon_L^+\) in (22), using (20) for the quadratic lower
bound. Its upper bound is \(0.758733\) on the 44 finite slabs
\(76\le L\le119\) (worst at \(L=76\)), and \(0.479378\) on the
entire tail \(L\ge120\). Some intermediate bounds are:

| Power \(j\) | Slab | Major upper \(U_j\) | Major quadratic lower | Upper budget |
|---|---:|---:|---:|---:|
| 18 | 76 | 1.153508 | 1.240921 | 0.758733 |
| 18 | 85 | 1.153508 | 1.240921 | 0.648433 |
| 18 | 119 | 1.153508 | 1.240921 | 0.495677 |
| 18 | \(\ge120\) | 1.153508 | 1.240921 | 0.479378 |

Hence an upper bound \(B<1\) for this expression gives
\[
 m_9(N)\le 1+B-4\varepsilon_N
       \le 2(1-\varepsilon_N)^2-(1-B).
\]
By the paper's weighted reflection lemma this gives a positive
eighteen-power representation coefficient. Its arithmetic bridge
then proves the at-most-eighteen theorem with the published
[binary Goldbach verification through \(4\cdot10^{18}\)](https://doi.org/10.1090/S0025-5718-2013-02787-1).
In particular we have the uniform inequality
\(m_9(N)\le2(1-\varepsilon_N)^2-0.241267\) from \(2^{79}\) onward.

The sharper representation result uses the coefficient of
\(T^2z^{17}\) directly at \(N\). On the two principal centers
in (9) having \(r=1\), the full pole coefficient divided by
\(2E_2\) is \(\mathbb E W(\sigma)\), where
\(\sigma=\sum_{i=1}^{17}2^{j_i}\) and the exponents are independent
uniform in \([1,L]\). In fact the signs of the two prime poles
disappear on squaring, \(N\) is even, and \(w_N(t)=w_N(N-t)\)
identifies the resulting convolution with \(W(\sigma)\).
Truncating the two integrals costs at most \(\Delta(5)<10^{-5}\).
On a cell where \(2^L/N\le c_*\), the main term is at least \(1-\eta\)
with
\[
 \eta=\frac{2\pi^2}{3}c_*^2
             \left(\frac{4\cdot17}{3L}+\frac{4\cdot17\cdot16}{L^2}\right).
\]
The rest of the major contribution, including the square replacement
everywhere on \(\mathfrak M\), costs at most \(U_{17}-1\) by (21).
The absolute minor contribution is bounded by
\(h(C_{\rm pair}^{\rm up}-I_{2,\mathrm{lo}}^{\mathfrak M})+X_{17}\). Thus the
normalized coefficient is at least \(1\) minus
\[
 (U_{17}-1)+\eta+10^{-5}+h(C_{\rm pair}^{\rm up}-I_{2,\mathrm{lo}}^{\mathfrak M})+X_{17}.
 \tag{25}
\]
Use \(c_*=2^L/N_l\) in each finite cell, and \(1/8\) in the
uniform tail. The budget in (25) is at most \(0.773545\) on all
finite cells (worst at \(L=75\)) and \(0.515262\) on the entire tail. Positivity
gives exactly 17 positive powers for the high range
\(N>604462298121296159965184\).
The paper's general bridge, with \(r=17\) and \(E=61\),
covers even \(38\le N\le H_{17}\) with exactly 17 powers, and
the verified base covers the remaining even \(N\ge4\) with zero
powers.
