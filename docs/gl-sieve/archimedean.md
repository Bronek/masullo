# The two summations for an arbitrary signature

Let $`k`$ have signature $`(r_1,r_2)`$, put $`r_\infty=r_1+r_2`$, and write $`n`$ for absolute ideal norm. In the square sum on the dual side of Goldmakher–Louvel §6 the zero residue is

```math
-2^{r_\infty-1}\kappa_k\widehat W(1),\qquad \kappa_k=\mathop{\rm Res}_{s=1}\zeta_k(s).
```

It occurs in every signature. It is independent of the summation scale and multiplies the same truncated Möbius sum as the Eisenstein correction. The residue on the direct side vanishes. All ideals below are nonzero integral ideals, with no ideal-class restriction.

Here GL denotes L. Goldmakher and B. Louvel, *A quadratic large sieve inequality over number fields*, arXiv:1112.1642v2. [GL, §3](https://arxiv.org/pdf/1112.1642v2#page=5)

<a name="sec-1"></a>

## 1. Mellin formulae

Use the convention $`\widehat h(s)=\int_0^\infty h(x)x^{s-1}\,dx`$. Put $`A_k=(2^{r_1}|d_k|(2\pi)^{-[k:\mathbb Q]})^{1/2}`$, $`\gamma(s)=\Gamma(s/2)^{r_1}\Gamma(s)^{r_2}`$ and $`D_k(s)=A_k^{2s-1}\gamma(s)/\gamma(1-s)`$. Write $`\alpha=\mathop{\rm Res}_{s=1}A_k^s\gamma(s)\zeta_k(s)=A_k\gamma(1)\kappa_k`$. The analytic inputs recalled here are the functional equations of the Dedekind zeta function and primitive quadratic Hecke $`L`$-functions of trivial infinite type, with root number $`+1`$, the usual polynomial growth in fixed vertical strips away from poles, Stirling's formula and the fixed-field bound $`\#\{a:n(a)\le x\}\ll_k x`$ for $`x\ge1`$. The field may have any class number or unit rank. [GL, (3.1)–(3.3) and (3.6)–(3.7)](https://arxiv.org/pdf/1112.1642v2) · [Sutherland, Lecture 18, ideal counting and the analytic class number formula](https://math.mit.edu/classes/18.785/2015fa/LectureNotes18.pdf)

Fix a nonnegative $`W\in C_c^\infty((1/2,5/2))`$ with $`W\ge1`$ on $`[1,2]`$, as in the fixed-gcd estimate. [Sieve, §4, (7)](report.md#eq-7) Its Mellin transform is entire and decreases faster than any power on closed vertical strips, by integration by parts. Define $`H_W`$ by its Mellin transform

<a name="eq-a1"></a>

```math
\widehat{H_W}(z)=D_k(z)\widehat W(1-z).
\qquad(\text{A1})
```

Use inverse Mellin transformation on any positive vertical line. The multiplier $`D_k`$ is holomorphic there and has polynomial growth on each such line by Stirling's formula. Shifting to the right gives rapid decay at infinity of $`H_W`$ and of each $`(x\,d/dx)^jH_W`$. Shifting to $`\Re z=-1/2`$ gives a polynomial of degree at most $`r_\infty-1`$ in $`\log x`$, plus $`O_{j,k,W}(x^{1/2})`$, at zero for each of these derivatives. The reason is the pole of $`D_k(z)`$ at 0, of order $`r_\infty`$. For $`W`$ as chosen the polynomial for $`H_W`$ has degree exactly $`r_\infty-1`$. In particular, when $`r_\infty>1`$, the expression $`\dot W(0)`$ in GL §§6.2–6.3 has no finite value in the ordinary sense. Formula (A1) at $`z=1/2`$ gives $`\widehat{H_W}(1/2)=\widehat W(1/2)`$, since $`D_k(1/2)=1`$. The Mellin transform used here agrees with the transform in GL (3.3) by its multiplier. [GL, §3](https://arxiv.org/pdf/1112.1642v2)

For a nonprincipal primitive quadratic $`\psi`$ of trivial infinite type and conductor norm $`F`$, Mellin inversion of $`L(s,\psi)\widehat W(s)U^s`$, followed by the functional equation on a line $`\Re s<0`$, gives

<a name="eq-a2"></a>

```math
\sum_a\psi(a)W(n(a)/U)=\frac{U}{\sqrt F}\sum_a\psi(a) H_W(Un(a)/F).
\qquad(\text{A2})
```

No poles are crossed. Interchange with the dual Dirichlet series is absolute on the transformed line. For all $`V>0`$, $`\sum_a |H_W(n(a)/V)|\ll_{k,W}V`$. When $`V\ge1`$, use shells of ratio 2 below $`V`$ and the estimate $`H_W(x)\ll (1+|\log x|)^{r_\infty-1}`$. The resulting series is dominated by $`V\sum_{\ell\ge0}2^{-\ell}(1+\ell)^{r_\infty-1}`$. Above $`V`$ use rapid decay and ideal counting. For $`V<1`$, every argument is at least 1 and $`\sum n(a)^{-2}<\infty`$ gives $`O(V^2)`$. Thus the left side of (A2) is $`O_{k,W}(\sqrt F)`$ uniformly in $`U`$, using direct counting for $`U\le\sqrt F`$ and the dual estimate otherwise. [GL, Lemma 3.2](https://arxiv.org/pdf/1112.1642v2)

Define the two square weights by $`f_0(x)=W(x^2)`$ and $`f_1(x)=H_W(x^2)`$. Change of variable on $`\Re s>0`$ gives the meromorphic continuations

<a name="eq-a3"></a>

```math
\widehat f_0(s)=\tfrac12\widehat W(s/2),\qquad
\widehat f_1(s)=\tfrac12D_k(s/2)\widehat W(1-s/2).
\qquad(\text{A3})
```

In particular $`\widehat f_0(1)=\widehat f_1(1)=\widehat W(1/2)/2`$. For $`i=0,1`$ let $`J_i`$ be the inverse Mellin transform of $`D_k(z)\widehat f_i(1-z)`$ on a line $`1<\Re z<2`$, with removable singularities filled in. Then for every $`U>0`$,

<a name="eq-a4"></a>

```math
\sum_v f_i(n(v)/U)
= \kappa_k U\widehat f_i(1)+c_i+
 U\sum_j J_i(Un(j)),\qquad
 c_0=0,\quad c_1=-2^{r_\infty-1}\kappa_k\widehat W(1).
\qquad(\text{A4})
```

For the proof move the contour of $`\widehat f_i(s)\zeta_k(s)U^s`$ from $`\Re s>1`$ to $`-1/2`$. The only possible residues are at 1 and 0. The residue at 1 is the stated integral. At zero, use $`\gamma(s)\sim2^{r_1}s^{-r_\infty}`$, $`\gamma(1)=\pi^{r_1/2}`$. The completed zeta function has residue $`-\alpha`$ at zero by reflection. Consequently

```math
\zeta_k(s)\sim-\alpha\,2^{-r_1}s^{r_\infty-1},\qquad
 D_k(s/2)\sim \frac{2^{r_\infty+r_1}}{A_k\gamma(1)}s^{-r_\infty}.
```

Multiplying gives precisely $`c_1`$. For $`f_0`$, analyticity of $`\widehat f_0`$ at zero gives $`c_0=0`$. The zeta functional equation on the new line and expansion of $`\zeta_k(1-s)`$ give the last sum in (A4). Stirling's formula and the decay of $`\widehat W`$ justify the contour shifts and interchanges. For a smooth test with a finite nonzero value at 0 the residue is $`h(0)\zeta_k(0)`$. The square weight $`f_1`$ for $`r_\infty>1`$ has the higher Mellin pole in (A3). [GL, Lemmas 3.1 and 3.3 and §§6.1–6.2](https://arxiv.org/pdf/1112.1642v2)

The secondary kernels have the tail bounds needed when the middle divisor range is truncated. For $`J_0`$ the factor multiplying $`D_k(z)`$ in its Mellin transform is entire. For $`J_1`$ the complete multiplier is

<a name="eq-a5"></a>

```math
\tfrac12D_k(z)D_k((1-z)/2)\widehat W((1+z)/2).
\qquad(\text{A5})
```

All candidate poles in $`\Re z>0`$ lie at $`z=1+2m`$, $`m=0,1,\ldots`$, and come from $`D_k((1-z)/2)`$. At $`z=1+2m`$ the order contributed by the numerator $`\gamma(-m)`$ is $`r_2+r_1\mathbf1_{2\mid m}`$. At those points the denominator $`\gamma(1-z)`$ in $`D_k(z)`$ has a pole of order $`r_\infty`$, so the singularities are removable. Thus one can shift the contour as far right as desired. Shifting it to $`\Re z=-1/2`$ crosses only the possible pole at zero, of order at most $`r_\infty`$. It follows for every nonnegative integer $`a`$ and $`\sigma_{\rm dec}>0`$ that

<a name="eq-a6"></a>

```math
|(x\partial_x)^a J_i(x)|\ll_{k,W,a,\sigma_{\rm dec}}
 \begin{cases}(1+|\log x|)^{r_\infty-1},&0\lt x\le1,\\x^{-\sigma_{\rm dec}},&x\ge1.\end{cases}
\qquad(\text{A6})
```

<a name="fixed-gcd"></a>

<a name="sec-2"></a>

## 2. Application at a fixed gcd

Use the notation of the fixed-gcd argument and write $`P=N/n(\mathfrak g)`$, $`F=n(bc)\asymp P^2`$, $`E=n(e)`$, $`B\asymp n(a_2)`$, $`R=2MN`$, $`\Xi=R^\delta`$. Here $`s=\prod_{p\in S}p`$ includes the auxiliary primes used for the narrow class group. In (A2) take $`U=M/E`$ and put $`G=n(\mathfrak g)`$. Since $`e\mid s\mathfrak g`$ and $`F\le4P^2`$, the dual scale $`X=EF/M`$ is at most $`4n(s)N^2/(GM)`$. The lower bound in (10) gives $`K/X\ge G(MN)^\nu/(4n(s))`$. For $`K\ge1`$ and sufficiently large $`R`$ this ratio is at least 1. Sum the absolute values over $`n(a)>K`$, which includes $`\mathop{\mathrm{sf}}_S(a)>K`$. On $`(2^lK,2^{l+1}K]`$ the bound is $`O_{k,W,\sigma_{\rm dec}}(2^lK(2^lK/X)^{-\sigma_{\rm dec}})`$. Summing over $`l\ge0`$ costs $`O_{k,W,\sigma_{\rm dec}}(K(X/K)^{\sigma_{\rm dec}})`$ for $`\sigma_{\rm dec}>1`$. The prefactors and the number of divisors of $`s\mathfrak g`$ grow at most polynomially in $`R`$, and $`\sum_{b,c}|w_bw_c|\ll_k P\|w\|^2`$. Choosing $`\sigma_{\rm dec}`$ large gives $`O_{j_0,k,s,W,\nu}(R^{-j_0}\|w\|^2)`$ for each $`j_0>0`$. For $`2\le R\le R_0(k,s,\nu)`$ the bound $`\sum_a|H_W(n(a)/X)|\ll_{k,W}X`$ following (A2) gives $`O_{k,s,W,\nu}(\|w\|^2)`$ after summation. Multiplication of the constant by $`R_0^{j_0}`$ gives the claimed bound on this interval too. [GL, §6.1](https://arxiv.org/pdf/1112.1642v2) · [Sieve, §4, (9)–(10)](report.md#eq-9)

After decomposing an unrestricted ideal as $`a_1a_2v^2`$, the inner sums are $`\sum_v f_i(n(v)/(V/n(d)))`$ with $`V=\sqrt{X/n(a_1a_2)}`$ as in GL 665–671. Set $`V_0=P\sqrt{E/(BM)}`$ on the dual side and $`V_0=\sqrt{M/B}`$ on the direct side. With $`\lambda_S=(2n(s))^{-1/2}`$ one has $`\lambda_S V_0\le V\le2V_0`$. Use $`Y=\lambda_S V_0/\Xi`$, $`Y'=2V_0\Xi`$ and $`L_{\rm sec}=\lceil4\Xi^2/\lambda_S^2\rceil`$ as in (12a). These thresholds give $`Y\le V/\Xi`$, $`Y'\ge V\Xi`$, $`L_{\rm sec}V/Y'\ge\Xi`$ and $`L_{\rm sec}\ge(Y'/V)^2`$. The original sum for $`n(d)>Y'`$ is a negligible tail by rapid decay of $`f_i`$. For $`n(d)\le Y'`$, use (A4), extend the integral to all $`d`$, subtract the surplus and retain the constant only on $`n(d)\le Y'`$. The secondary sum for $`n(d)\le Y`$ has arguments $`\ge \Xi n(j)`$. In $`Y\lt n(d)\le Y'`$, the tail $`n(j)>L_{\rm sec}`$ has arguments $`\ge \Xi n(j)/L_{\rm sec}`$. By counting ideals, $`\sum_{n(j)>L_{\rm sec}}(n(j)/L_{\rm sec})^{-\sigma_{\rm dec}}\ll_{k,\sigma_{\rm dec}}L_{\rm sec}`$ for $`\sigma_{\rm dec}>1`$. These tails give $`O_{j_0,k,s,W,\nu,\delta}(R^{-j_0})\|w\|^2`$ after all sums, by (A6) and arbitrary $`\sigma_{\rm dec}`$. For bounded $`2\le R\le R_0(k,S,\nu,\delta)`$, all positive scales $`V/n(d)`$ in these sums lie in a fixed compact subinterval of $`(0,\infty)`$. Absolute convergence, finitely many possible divisors and bounded row and column norms give $`O(\|w\|^2)`$ uniformly for all these tails. Enlarging the constant by $`R_0^{j_0}`$ supplies the same $`R^{-j_0}`$ estimate. The direct and dual integrals have the identical coefficient $`\kappa_k\widehat W(1/2)/2`$. The term called $`E_2`$, whose sign is subtracted, has positive coefficient $`-c_1=2^{r_\infty-1}\kappa_k\widehat W(1)`$. It has precisely the divisor dependence and the corrected $`M/P`$ sieve weight of the Eisenstein computation. [GL, §§6.2–6.3](https://arxiv.org/pdf/1112.1642v2) · [Sieve, §4, (11)](report.md#eq-11)

Each retained weight in $`E_3`$ is $`J_1(C_1e^{y/2})`$, where $`y=\log(n(b)n(c)/P^2)\in[0,\log4]`$, $`C_1=n(j)P\sqrt{E/(M n(a_1a_2))}/n(d)`$, and $`C_1\gg1/\Xi`$ throughout the middle range. Insert a fixed smooth compactly supported cut-off in $`y`$ equal to 1 on this interval. Its product with this weight has its first two derivatives as well as itself bounded by $`O_{k,W}((1+\log \Xi)^{r_\infty-1})`$ by (A6), since on the fixed extension of the interval the argument still exceeds a constant times $`\Xi^{-1}`$. Two integrations by parts give an integrable Fourier majorant $`O_{k,W}((1+\log \Xi)^{r_\infty-1}(1+|\xi|)^{-2})`$. Fourier inversion factors the phases into separate column factors. The Fourier coefficient may depend on the row and fixed divisors and has this same majorant. The direct kernel $`J_0`$ is column-independent and satisfies the identical bound on its retained range. In applying Cauchy–Schwarz keep the exact joint indicator on $`n(d)=n(d_1d_2)`$ (dual) or $`n(d)=n(d_0)n(d_1d_2)`$ (direct). For the two secondary terms it is $`\mathbf1_{Y\lt n(d)\le Y'}`$, for the constant it is $`\mathbf1_{n(d)\le Y'}`$ and for the excess integrals it is $`\mathbf1_{n(d)>Y'}`$. At fixed frequency, take the uniform Fourier majorant on this support, then drop the indicator from each nonnegative sum of squares as in the proof of (12). Hence the five divisor weights of the Eisenstein table acquire at most a factor $`O_{k,W}((1+\log R)^{r_\infty-1})`$, absorbed into an arbitrarily small power of $`R`$. All constants in these analytic steps depend only on the field, the fixed bad-prime radical, $`W`$ and the indicated exponents. [Heath-Brown, §5, separation following (17)](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf#page=23) · [Sieve, §4, (12a)](report.md#eq-12a)

<a name="sec-3"></a>

## 3. Numerical check

The three abelian fields are $`\mathbb Q(\sqrt5)`$, $`\mathbb Q(\sqrt{-5})`$ and the real cubic subfield $`\mathbb Q(\zeta_7)^+`$. The script generates ideal counts by Dirichlet convolution from $`\zeta_k=\zeta L(\chi_{d_k})`$ in the quadratic cases and $`\zeta_k=\zeta L(\chi)L(\bar\chi)`$ for a cubic character modulo 7 in the third. It takes $`W(x)=\pi^{-1/2}\exp(-(\log x)^2)`$, which decreases rapidly with all logarithmic derivatives at 0 and infinity and has Mellin transform $`\exp(s^2/4)`$. This Mellin test weight admits the contour shifts above. The fixed-gcd tests of (9) use a compactly supported majorant satisfying the conditions of §4 of the sieve. [Numerical checks, §7](report.md#sec-7) The two finite ideal sums are computed by Mellin inversion on $`\Re s=2.7`$ using (A3) and (A5) separately. Subtraction of the dual sum and the integral term gives a numerical value to compare with $`c_1`$. The quadratic field residues used are $`2\log((1+\sqrt5)/2)/\sqrt5`$ and $`2\pi/\sqrt{20}`$ from the quadratic class number formula. In the cyclic cubic case, finite Fourier summation for the even character gives $`\kappa_k=\tfrac17|\sum_{a=1}^6\chi(a)\log(2\sin(\pi a/7))|^2`$.

The fourth field is $`\mathbf Q(\theta)`$, $`\theta^3=2`$, of mixed signature $`(1,1)`$. Its integer basis is $`1,\theta,\theta^2`$, its discriminant is $`-108`$, its class number is one and $`\theta-1`$ is a fundamental unit. Since $`(\theta-1)^{-1}=1+\theta+\theta^2`$, the residue is $`2\pi\log(1+\theta+\theta^2)/\sqrt{108}`$ by the class number formula. For $`p=2,3`$ there is one degree-one prime (a triple root modulo $`p`$). At every other prime, counting the roots of $`x^3-2`$ modulo $`p`$ gives residue degrees $`(3)`$, $`(1,2)`$ or $`(1,1,1)`$ according as the count is zero, one or three. Multiplication of the geometric series at these prime ideal norms gives the ideal counts independently of the residue. Both gamma factors enter (A5) at this signature. [LMFDB, field 3.1.108.1](https://www.lmfdb.org/NumberField/3.1.108.1)

At $`U=0.6,1,2.4`$ the four observed constants were respectively $`-1.1053120395`$, $`-1.8040081324`$, $`-1.5421649535`$ and $`-2.0919959943`$, in the order of fields above. For each abelian field the coarse and fine runs use (ideal cut-off, mesh) $`(600,0.1)`$ and $`(1800,0.07)`$. For the mixed cubic they use $`(1800,0.1)`$ and $`(5400,0.07)`$. The largest coarse discrepancy was below $`9\cdot10^{-10}`$. All twelve fine comparisons agreed within $`1.2\cdot10^{-13}`$. [Check script](check_archimedean.py)
