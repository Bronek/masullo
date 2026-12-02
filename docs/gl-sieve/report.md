# A quadratic large sieve for abstract Hecke families

Under the stated analytic and arithmetic inputs, `General.numberFieldFamilySieve_narrow` formalises (1) for primitive quadratic ray characters of trivial infinite type. It takes the two recurrent-prime conditions of §1. The proof derives the comparison data of §3 and identifies the family factor with the number of distinct reciprocity sign rows on recurrent colours. The theorem on paper also allows real sign characters at infinity. [Formal statements and hypotheses](../../README.md#the-quadratic-large-sieve-over-a-number-field)

Throughout these notes GL denotes L. Goldmakher and B. Louvel, *A quadratic large sieve inequality over number fields*, arXiv:1112.1642v2. [GL, §§1–7](https://arxiv.org/pdf/1112.1642v2)

<a name="sec-1"></a>

## 1. The replacement theorem

**Theorem.** Let $`k`$ be a number field and $`\mathfrak c`$ a nonzero integral ideal. A star denotes a squarefree nonzero integral ideal prime to $`\mathfrak c`$, including the unit. For each starred $`b`$ let $`\chi_b`$ be a primitive Hecke character of order dividing two, extended by zero at ideals meeting its conductor. Fix a colouring $`[\cdot]`$ of the starred ideals by a finite set $`G`$. A colour is *recurrent* if infinitely many prime ideals outside $`\mathfrak c`$ have that colour. Assume the following two conditions.

1. There is a sign function $`C`$ on pairs of colours such that $`\chi_b(q)=C([b],[q])\chi_q(b)`$ for every starred $`b`$ and every prime $`q\nmid b\mathfrak c`$ of recurrent colour. This equality includes zero values.
2. For distinct primes $`q,q'\nmid\mathfrak c`$ of the same recurrent colour the primitive character inducing $`\chi_q\chi_{q'}`$ has conductor $`qq'`$.

Write $`n`$ for the absolute ideal norm. Then for $`M,N\ge1,\ \varepsilon>0`$,

<a name="eq-1"></a>

```math
\sum_{n(a)\le M}^{\ast}\left|\sum_{n(b)\le N}^{\ast}z_b\chi_b(a)\right|^2
 \ \le\ C_{k,\mathfrak c,\varepsilon}\,L\,(MN)^\varepsilon(M+N)
                 \sum_{n(b)\le N}^{\ast}|z_b|^2 .\qquad(\text{1})
```

Take $`L`$ to be the number of distinct functions $`u\mapsto C([b],u)`$ on recurrent colours, as $`b`$ ranges over the starred indices. Thus $`L\le |\mathop{\mathrm{im}}[\cdot]|\le |G|`$. There is no class number or signature restriction. All constants apart from the displayed $`L`$ are independent of the family, its exceptional primes and its conductors. [GL, §1, Definition 1 and Theorem 1.1](https://arxiv.org/pdf/1112.1642v2) · [Published article](https://doi.org/10.1017/S0305004112000370)

Thus the abstract definition implies the fixed-family theorem. The statement that fails is uniformity over all reciprocity laws at fixed $`k,\mathfrak c`$. In the rational example with $`\mathfrak c=(4)`$, delete the primes up to $`X`$ from each character index and record their parity and residue data in the class. The matrix up to $`M=N=X`$ consists entirely of ones. Let $`K`$ count the odd squarefree integers up to $`X`$. With all $`K`$ coefficients equal to one, (1) requires $`K^3\le (C_{k,\mathfrak c,\varepsilon}L)X^{2\varepsilon}(2X)K`$. Since $`K\sim4X/\pi^2`$, the total factor $`C_{k,\mathfrak c,\varepsilon}L`$ is $`\gg X^{1-2\varepsilon}`$. Threshold deletion gives the same matrix with $`L=2K`$, so the total factor is $`\gg_\varepsilon L^{1-2\varepsilon}`$ for $`0<\varepsilon<1/2`$. [Threshold example, §6, (L7)](linear.md#eq-l7) · [Rank-one construction in Lean](../../Masullo/QRH/MeanSquare/RationalRankOne.lean)

**What the proof uses.** Every quadratic family in GL Definition 1 satisfies the two conditions above, taking the primitive character inducing a product as in GL §§2 and 6.1. The proof of (3) uses reciprocity with an auxiliary prime of the same recurrent colour. The partition in (4)–(5) uses it with a recurrent prime outside the fixed set $`S`$ of §2. The target colouring need not be multiplicative. The comparison family's class map $`\ell`$ is multiplicative, a property used in (9). Trivial infinite type can also be omitted for the given quadratic characters. The analytic proof below uses one auxiliary family with trivial infinite type, exact tame conductor and multiplicative Kummer parameters. Every abstract family is compared to this one after a bounded number of partitions. For the four residue-symbol families in §6, a simpler uniform statement also holds. For a fixed excluded set containing the dyadic primes, any assignment with exact conductor $`b`$ away from that set on squarefree indices $`b`$ prime to it satisfies the sieve with a constant depending only on the field, the excluded primes and the exponent. The conductor-ordered corollary in §3 proves this directly.

In Lean, `Comparison.NarrowFamily` states conditions 1–2 for a given finite colouring and sign function. Only colours of starred ideals enter the conditions. In condition 2 the primitive character has conductor $`qq'`$ and agrees with $`\chi_q\chi_{q'}`$ at all but finitely many primes. `Comparison.NarrowFamily.recurrentComparison` derives the comparison used in the partition, and `Comparison.NarrowFamily.signRowCount_eq` identifies the factor in `General.numberFieldFamilySieve_narrow` with the $`L`$ in (1). `Comparison.NarrowFamily.signRowCount_le_classImage` bounds $`L`$ by the number of colours attained on starred indices. The column predicate `QuadraticColumns` requires trivial infinite type because its finite ray character is trivial on every principal ideal with an integral generator congruent to 1 modulo the conductor, irrespective of the generator’s real signs. [Family and sign rows](../../Masullo/QRH/MeanSquare/FamilySignRows.lean) · [Partition](../../Masullo/QRH/MeanSquare/FamilyPartition.lean) · [Sieve theorem](../../Masullo/QRH/MeanSquare/General/Sieve.lean)

<a name="sec-2"></a>

## 2. A comparison family and a local identity

Let $`S`$ be a fixed finite set of finite primes containing those dividing $`2\mathfrak c`$. Enlarge it by finitely many primes whose classes generate the narrow ideal class group, for instance by factoring integral representatives of generators. This choice depends only on $`k,\mathfrak c`$. Put $`s=\prod_{p\in S}p`$. In §§2, 4 and 5 a good ideal means one prime to $`s`$. Each prime $`p\notin S`$ has a totally positive $`x_p\in k^\times`$ with divisor $`p`$ outside $`S`$. Indeed a fractional product of primes in $`S`$ adjusts $`p`$ to the principal narrow class. For a good ideal $`b`$ set $`x_b=\prod_{p^j\parallel b}x_p^j`$. Let $`\beta_b`$ be the primitive quadratic Kummer character attached to $`x_b`$, including the trivial character for a square. The product rule $`\beta_b\beta_d=\beta_{bd}`$ is exact for idèle characters. The ideal value of a primitive character is extended by zero when the ideal meets its conductor.

The local inputs recalled here are quadratic local and global reciprocity, finiteness of ray class groups, and Hensel's lemma. At an odd prime a quadratic character is either unramified or has conductor exponent one, with a unique possible nontrivial restriction to local units. Indeed the principal units are squares and the residue field has cyclic multiplicative group. For $`k_v(\sqrt{x})`$ at such a prime, even valuation gives a split or unramified algebra, and odd valuation gives a ramified one. At $`v\mid2`$, $`1+\mathfrak p_v^{2v(2)+1}`$ consists of squares by Hensel's lemma. Thus the group $`T`$ of quadratic idèle class characters unramified outside $`S`$ at finite places, allowing signs at the real places and the trivial character, is finite. It lies in the character group of the narrow ray class group of modulus $`\prod_{v\in S}\mathfrak p_v^{2v(2)+1}`$. For squarefree good $`b`$, the conductor of $`\beta_b`$ outside $`S`$ is exactly $`b`$ and its infinite type is trivial. Put

```math
\ell(b)=(x_b\bmod k_v^{\times2})_{v\in S}
      \ \in\mathcal V_S=\prod_{v\in S} k_v^\times/k_v^{\times2}.
```

This finite group records the entire local character at $`S`$. For coprime good indices the product formula for $`(x_b,x_a)_v`$ gives reciprocity with sign $`C_0(\ell(b),\ell(a))=\prod_{v\in S}(x_b,x_a)_v`$. Outside $`S`$ only primes of $`ab`$ contribute, giving the two residue symbols, and the infinite symbols are 1. On noncoprime squarefree good indices both entries vanish. All bounds for this comparison family below are uniform in the choices of $`x_p`$. [Milne, *Class Field Theory*, III, Remarks 4.5 and 4.8, and V, Theorem 5.3(a) and Example 5.4](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=188) · [GL's related construction, §2](https://arxiv.org/pdf/1112.1642v2)

**Separation at a bad prime.** For any pair of quadratic idèle characters $`\chi_b,\chi_c`$ whose primitive product $`\Psi`$ is unramified at $`p`$, fix a local uniformiser $`\pi_p`$. Then $`\Psi(p)=\chi_{b,p}(\pi_p)\chi_{c,p}(\pi_p)`$. The two factors are signs even for ramified characters. Changing $`\pi_p`$ changes their product by the value of an unramified character on a unit, hence by 1. This repairs the primitive evaluation at the bad primes in the proof of GL Lemma 7.2(ii) without choosing a generator of a global ideal. For the comparison family and coprime equal-class $`b,c`$, $`\Psi=\beta_{bc}`$ is locally trivial at $`S`$ and has conductor $`bc`$. Define $`\vartheta_b(h)`$ by using $`\beta_{b,p}(\pi_p)`$ at $`p\in S`$, ordinary ideal values elsewhere, and multiplying with the valuations of the integral ideal $`h`$. Then $`|\vartheta_b(h)|\le1`$ and on every good row $`a`$,

<a name="eq-2"></a>

```math
\Psi(ha)=[\vartheta_b(h)\beta_b(a)] [\vartheta_c(h)\beta_c(a)].\qquad(\text{2})
```

Outside $`S`$ there is at most one ramified factor at each prime, so the usual zero extensions there give exactly this equality. At $`S`$ the comparison family's equal-class products could equivalently use 1 for both factors. The uniformiser formula also covers the Eisenstein mod-4 classes, where the local product can be unramified without the separate factors being unramified. [GL, §6.1 and proof of Lemma 7.2(ii)](https://arxiv.org/pdf/1112.1642v2) · [Eisenstein local values](examples.md#eisenstein)

<a name="sec-3"></a>

## 3. Transferring the estimate with uniform constants

For now suppose the matrix $`\beta_b(a)`$ on squarefree good rows and columns satisfies (1) with a constant depending only on $`k,S,\varepsilon`$. Sections 4–5 prove this assertion independently of the abstract-family theorem.

**Prime columns.** Call a prime outside $`\mathfrak c`$ recurrent if infinitely many primes outside $`\mathfrak c`$ have its colour. All but finitely many are recurrent. Fix a recurrent prime $`q\notin S`$, and any $`p\nmid\mathfrak c`$, including $`p=q`$. Choose $`q'\ne p,q`$ of the colour of $`q`$ outside $`S`$ and the conductor of $`\chi_p`$. Since $`\chi_p(q')\ne0`$, reciprocity forces $`\chi_{q'}(p)\ne0`$. The primitive product of $`\chi_q,\chi_{q'}`$ has conductor $`qq'`$. Twisting by a character unramified at $`p`$ leaves the conductor exponent there unchanged. Hence $`f(\chi_q)`$ outside $`\mathfrak c`$ is exactly $`q`$. In particular $`\chi_q`$ is unramified at every prime of $`S`$ that could divide a starred index. Uniqueness of the quadratic inertia character at an odd prime gives

<a name="eq-3"></a>

```math
\chi_q=\theta_q\beta_q\quad\text{as idèle characters},
                    \qquad \theta_q\in T.\qquad(\text{3})
```

The row count $`L`$ in (1) is defined for the chosen finite colouring witness. Once the family and its class map are fixed, so are the entries counted by $`L`$: for each recurrent colour $`u`$, choose a prime $`q`$ of that colour outside $`b`$ and the conductor of $`\chi_b`$. Reciprocity gives $`\chi_q(b)\ne0`$ and $`C([b],u)=\chi_b(q)/\chi_q(b)`$. Every admissible sign function for this class map consequently gives the same $`L`$.

**Composite columns.** Write a starred $`b=b_0t`$ with $`b_0\mid s`$ and $`t`$ good. Put $`s_0=\#\{p\in S:p\nmid\mathfrak c\}`$. Only these $`s_0`$ primes can divide $`b_0`$, so $`b_0`$ has at most $`2^{s_0}`$ choices. Partition by $`b_0`$, by the sign row $`C([b],\cdot)`$ on recurrent colours, by $`\ell(t)`$, and by the evaluation homomorphism $`T\to\{\pm1\},\ \theta\mapsto\theta(t)`$. There are at most

<a name="eq-4"></a>

```math
2^{s_0} L\, |\mathcal V_S|\, |T|\qquad(\text{4})
```

parts, since $`T`$ is a finite elementary abelian 2-group. In each nonempty part there is a single quadratic idèle character $`\delta`$ with

<a name="eq-5"></a>

```math
\chi_b=\delta\,\beta_t .\qquad(\text{5})
```

Indeed, for every recurrent $`q\notin S`$ away from $`b`$ and the finite conductors concerned, reciprocity twice gives

```math
(\chi_b\beta_t)(q)
   = C([b],[q])\,\chi_q(b_0)\,\theta_q(t)\,C_0(\ell(t),\ell(q)).
```

The right side is identical for any two members of the part. To deduce equality of primitive characters, include the finitely many excluded primes and the conductors in a common narrow modulus. Multiplicativity gives agreement on every ideal prime to that modulus, hence equality of the inducing characters. The twist in (5) may have large conductor. Within a part $`b_0`$ is fixed and distinct $`t`$ give distinct tame conductors for $`\beta_t`$, so (4) also bounds the multiplicity of any character in the original indexing.

**Rows at the conductor of the twist.** Let $`\mathfrak d_\delta`$ be the squarefree product of primes outside $`S`$ ramified in $`\delta`$. In a fixed part write a starred row $`a=a_0 r h`$, with $`a_0\mid s,\ r=(a/a_0,\mathfrak d_\delta)`$, so $`h`$ is good and prime to $`\mathfrak d_\delta`$. A nonzero entry requires $`r\mid t`$. Indeed, if $`p\mid r,\ p\nmid t`$, (5) has one ramified and one unramified factor at $`p`$. Write $`t=rv`$ for the remaining columns. Since $`h`$ is prime to $`r\mathfrak d_\delta`$ and good, (5) gives the following identity at the level of **ideal values**, including zeros at $`p\mid(h,v)`$.

<a name="eq-6"></a>

```math
\chi_b(a)=\chi_b(a_0r)\,\delta(h)\,\beta_r(h)\,\beta_v(h).\qquad(\text{6})
```

At the removed primes the first factor uses the actual primitive value and permits two ramified factors to cancel. For fixed $`a_0,r`$ absorb this first factor into $`z_{b_0rv}`$. Discard the row signs and enlarge the $`h`$-sum to the full good cut-off $`M/n(r)`$. The good columns $`v`$ have norm at most $`N/n(r)`$. Empty boxes cost zero. The comparison sieve bounds the contribution by

```math
C_{k,S,\varepsilon}(MN)^\varepsilon (M+N)\,
    n(r)^{-1-2\varepsilon}\sum_{b:\ r\mid t}|z_b|^2 .
```

Every column's sum of $`n(r)^{-1-2\varepsilon}`$ is at most $`\zeta_k(1+2\varepsilon)`$. Sum over the at most $`2^{s_0}`$ choices of $`a_0`$ and use Cauchy–Schwarz to combine the column parts in (4). Their squared coefficient norms sum to the original squared norm. This proves (1), uniformly even in the conductor of $`\delta`$. [Detailed transfer proof, (A)–(B)](structure.md#transfer)

**Conductor-ordered consequence.** For the set of all distinct primitive Hecke characters of order dividing two and finite conductor norm $`\le Q`$, including all real signatures, the same sieve on squarefree rows of norm $`\le M`$ has constant $`C_{k,\varepsilon}`$ and right side $`(MQ)^\varepsilon(M+Q)\sum |z_\chi|^2`$. To see this, choose $`S`$ for $`\mathfrak c=(1)`$. The conductor outside $`S`$ is a squarefree ideal $`t`$ of norm $`\le Q`$, and $`\chi\beta_t\in T`$. Partition by this twist and split off the $`S`$-part of each row as in (6), now with $`\mathfrak d_\delta=1`$. In a twist part $`t`$ determines $`\chi`$. A conductor ceiling $`n(f_b)\le A n(b)`$ and character multiplicity $`\le J`$ therefore also suffice, *without reciprocity*, with $`Q=\max(1,A)N`$ and factor $`J`$ by grouping the coefficients. For the exact-conductor statement in §1, the prime-to-excluded part of the conductor recovers the index, so $`J=1`$. Its part at an excluded prime $`p`$ has exponent at most $`2v_p(2)+1`$, giving a field- and set-dependent $`A`$. This argument also handles the additional primes chosen to generate the narrow class group.

<a name="sec-4"></a>

## 4. The general fixed-gcd estimate for the comparison family

Here and through §5 a star means squarefree and prime to $`s`$. Let $`\mathcal L_{\rm dy}(X,Y)`$ denote the squared operator norm of $`\beta_b(a)`$ on starred dyadic shells $`X\lt n(a)\le2X`$, $`Y\lt n(b)\le2Y`$. Write $`\mathcal L(X,Y)`$ for the corresponding full cut-offs, and put either norm equal to zero for an empty block. Write $`R=2MN`$. Fix a nonnegative $`W\in C_c^\infty((1/2,5/2))`$ with $`W\ge1`$ on $`[1,2]`$. All the constants through §5 may depend on $`k,S,W`$ and the indicated small exponents. The counting inputs are the fixed-field ideal count $`\#\{a:n(a)\le x\}\ll_k x`$ for $`x\ge1`$, the prime ideal theorem and $`\tau(a)^j\ll_{k,j,\eta} n(a)^\eta`$ for fixed $`j`$ and every $`\eta>0`$. The last bound follows by multiplying the prime-power inequalities, treating the finitely many small prime norms separately. [Sutherland, ideal counting](https://math.mit.edu/classes/18.785/2015fa/LectureNotes18.pdf) · [Serre, prime ideal theorem, §3.1.2](https://www.college-de-france.fr/media/professeurs-honoraires/UPL6386850193290496047_cours_Taiwan_avril__10juin_2011__5.pdf#page=24) · [GL, §§4–7](https://arxiv.org/pdf/1112.1642v2)

**The analytic input for general signature.** Put $`r_\infty=r_1+r_2`$, $`\kappa=\mathop{\mathrm{Res}}_{1}\zeta_k`$, $`A_k=(2^{r_1}|d_k|(2\pi)^{-[k:\mathbf Q]})^{1/2}`$, $`\gamma(z)=\Gamma(z/2)^{r_1}\Gamma(z)^{r_2}`$, and $`D_k(z)=A_k^{2z-1}\gamma(z)/\gamma(1-z)`$. Hats denote the Mellin transform $`\int_0^\infty h(x)x^{z-1}dx`$. Let $`H_W`$ have transform $`D_k(z)\widehat W(1-z)`$. For a nonprincipal primitive quadratic $`\Psi`$ of trivial infinite type and conductor norm $`F`$, its Hecke functional equation (quadratic root number $`+1`$) gives

<a name="eq-7"></a>

```math
\sum_a\Psi(a)W(n(a)/U)=\frac{U}{\sqrt F}\sum_j\Psi(j)H_W(U n(j)/F)
                    \ll_{k,W}\sqrt F,\qquad U>0.\qquad(\text{7})
```

Here and below unrestricted ideal sums omit the zero ideal. Put $`f_0(x)=W(x^2)`$ and $`f_1(x)=H_W(x^2)`$. The second summation, now untwisted, is

<a name="eq-8"></a>

```math
\sum_v f_i(n(v)/U)
 =\kappa U\,\widehat W(1/2)/2+c_i+U\sum_j J_i(Un(j)),
 \qquad c_0=0,\quad c_1=-2^{r_\infty-1}\kappa\widehat W(1).\qquad(\text{8})
```

Each $`J_i`$ and each fixed logarithmic derivative decays faster than any power at infinity and is $`O((1+|\log x|)^{r_\infty-1})`$ at zero. In particular the constant for the transformed square weight occurs in *every* signature. For $`r_\infty>1`$, $`H_W(0)`$ in GL's formal second summation cannot in general be evaluated as a finite number. Moreover the coefficient for the integral is the residue of the uncompleted zeta function, $`\kappa=\alpha_k/(A_k\gamma(1))`$ in GL's notation. This matters when $`r_1>0`$. [GL, (3.1)–(3.7), Lemmas 3.1–3.3 and §§6.2–6.3](https://arxiv.org/pdf/1112.1642v2)

For the residue in (8), $`\widehat f_1(z)=D_k(z/2)\widehat W(1-z/2)/2`$ and $`\zeta_k(z)=\zeta_k(1-z)/D_k(z)`$. Thus $`D_k(z/2)/D_k(z)\to 2^{r_\infty}`$ at zero, and their product in the Mellin integrand gives the simple residue $`c_1`$ independently of $`U`$. The two first moments coincide since $`D_k(1/2)=1`$. For the secondary transform the apparent poles of $`D_k(z)D_k((1-z)/2)`$ at $`z=1+2m`$ cancel against zeros of $`D_k(z)`$. Contour shifts then give the stated decay and logarithmic bounds. The details include the justified contour shifts, the bound (7) for small as well as large $`U`$, and all the tail estimates used below. They take as inputs the classical functional equations and vertical strip bounds, not the printed Lemma 3.1. [Mellin formulae (A1)–(A6)](archimedean.md#eq-a1) · [Hecke functional equation in GL §3](https://arxiv.org/pdf/1112.1642v2#page=5)

**The fixed-gcd sum.** For an arbitrary ideal write $`a=a_1a_2v^2`$ uniquely with $`a_1\mid s`$, $`a_2`$ starred, and put $`\mathop{\mathrm{sf}}_S(a)=n(a_2)`$. Fix the original column class $`u\in\mathcal V_S`$, a starred gcd $`g`$, $`G=n(g)`$ and $`P=N/G`$, with $`M,N\ge1`$. For the original coefficients supported on the starred $`N`$-shell put $`w_b=z_{gb}`$ if $`gb`$ is starred of class $`u`$, zero otherwise, and $`Z^2=\sum|w_b|^2`$. The $`w`$-support lies in $`(P,2P]`$. Every supported pair $`b,c`$ satisfies $`\ell(b)=\ell(g)^{-1}u=\ell(c)`$, since $`\ell(gb)=\ell(g)\ell(b)`$ and $`\ell(gc)=\ell(g)\ell(c)`$. For coprime $`b,c`$ the product of the original columns on good rows is $`\mathbf1_{(a,g)=1}\Psi(a)`$ by multiplicativity, with $`\Psi=\beta_{bc}`$ as in (2). The local sum in GL (5.2), is therefore

<a name="eq-9"></a>

```math
\Sigma=\sum_{(b,c)=1}w_b\overline{w_c}
           \sum_{\substack{(a,sg)=1\\ \mathop{\mathrm{sf}}_S(a)>K}} W(n(a)/M)\Psi(a).\qquad(\text{9})
```

Suppose first $`P,K\ge1`$, so the reduced columns exclude the unit, $`\Psi`$ is nonprincipal and $`F=n(bc)\in(P^2,4P^2]`$. For $`\nu>0`$ take the window

<a name="eq-10"></a>

```math
N^2(MN)^\nu/M\le K\le M.\qquad(\text{10})
```

GL imposes the stronger upper bound $`K\le M(MN)^{-\nu}`$. Here $`K\le M`$ gives $`\sqrt{M/B}\ge1`$ and includes every starred row of the $`M`$-shell in (9) after smoothing. The lower endpoint in (10) uses $`MN`$, while $`R=2MN`$ also covers $`M=N=1`$.

Subtract the sum with $`\mathop{\mathrm{sf}}_S(a)\le K`$ from the unrestricted sum in (9). In the latter remove $`(a,sg)=1`$ by Möbius inversion over $`e\mid sg`$. Formula (7) gives a dual sum at scale $`X=E F/M`$, $`E=n(e)`$, with outer factor $`M\mu(e)\Psi(e)/(E\sqrt F)`$. Since $`e\mid sg`$ and $`F\le4P^2`$, one has $`X\le4n(s)N^2/(GM)`$ and $`K/X\ge G(MN)^\nu/(4n(s))`$. If $`R\ge R_{\rm tail}:=2(4n(s))^{1/\nu}`$, then $`K/X\ge1`$. The condition $`\mathop{\mathrm{sf}}_S(a)>K`$ implies $`n(a)>K`$. Ideal counting on $`(2^lK,2^{l+1}K]`$ and rapid decay give $`\sum_{n(a)>K}|H_W(n(a)/X)|\ll_{k,W,\sigma_{\rm dec}}K(X/K)^{\sigma_{\rm dec}}`$ for every $`\sigma_{\rm dec}>1`$. The prefactor, the number of $`e\mid sg`$ and $`K`$ are polynomially bounded in $`R`$, and $`\sum_{b,c}|w_bw_c|\ll_k PZ^2`$ by ideal counting and Cauchy–Schwarz. For any $`j_0>0`$ one can therefore choose $`\sigma_{\rm dec}`$ to make the total tail $`O_{k,s,W,\nu,j_0}(R^{-j_0}Z^2)`$. For $`2\le R\le R_{\rm tail}`$ the full absolute dual sum is $`\ll_{k,W}X`$ by the estimate following (A2). All scales and prefactors are bounded there, so the total is $`O_{k,s,W,\nu}(Z^2)`$, which has the same claimed bound on multiplying the constant by $`R_{\rm tail}^{j_0}`$. [Absolute dual sum, (A2)](archimedean.md#eq-a2)

In the direct sum use $`X=M`$, with $`a_1=1`$ and $`(a_2,g)=1`$. The remaining square $`v^2`$ has $`(v,mbc)=1`$, with $`m=1`$ on the dual side and $`m=sg`$ on the direct side. For $`V=\sqrt{X/n(a_1a_2)}`$ its sum is

<a name="eq-11"></a>

```math
\sum_{d\mid mbc}\mu(d)\sum_v f_i(n(v)/(V/n(d))),\qquad(\text{11})
```

besides the factor $`\Psi(a_1a_2)`$. The dual side uses $`i=1`$ and the direct side $`i=0`$.

Divide $`n(a_2)\le K`$ into blocks $`(B,2B]`$, $`B`$ a power of two starting at 1, including the unit in the first block and intersecting each block with $`[1,K]`$. Set $`\Lambda_B=\sqrt{M/B}`$, $`\Xi=R^\delta`$ for $`0<\delta<1/10`$, and let $`V_0=P\sqrt{E/(BM)}`$ on the dual side and $`V_0=\Lambda_B`$ on the direct side. Put $`\lambda_S=(2n(s))^{-1/2}`$. Since $`1\le n(a_1)\le n(s)`$ and $`P^2\lt F\le4P^2`$, both sides satisfy $`\lambda_S V_0\le V\le 2V_0`$. Use the column-independent thresholds

```math
Y=\lambda_S V_0/\Xi,\qquad Y'=2V_0\Xi,\qquad L_{\rm sec}=\left\lceil 4\Xi^2/\lambda_S^2\right\rceil .
```

They give $`Y\le V/\Xi`$, $`Y'\ge V\Xi`$, $`L_{\rm sec}V/Y'\ge\Xi`$ and $`L_{\rm sec}\ge(Y'/V)^2`$. For $`n(d)>Y'`$ the original sum in (11) decays rapidly. Otherwise insert (8), extend the integral over all $`d`$ and subtract its excess. Keep the constant for $`n(d)\le Y'`$ and keep the secondary sum only for $`Y\lt n(d)\le Y'`$, $`n(j)\le L_{\rm sec}`$. On discarded dual tails the arguments are at least $`\Xi n(j)`$ or $`\Xi n(j)/L_{\rm sec}`$ past $`L_{\rm sec}`$. Since $`\sum_{n(j)>L_{\rm sec}}(n(j)/L_{\rm sec})^{-\sigma_{\rm dec}}\ll_{k,\sigma_{\rm dec}}L_{\rm sec}`$ for $`\sigma_{\rm dec}>1`$, these changes cost $`O_{k,s,W,\nu,\delta,j_0}(R^{-j_0}Z^2)`$ for each $`j_0>0`$. These estimates first apply for sufficiently large $`\Xi`$ (in particular the original direct sum above $`Y'`$ is empty for $`\Xi\ge\sqrt{5/2}`$). For all truncations together, take $`R_0=\max\{R_{\rm tail},(5/2)^{1/(2\delta)}\}`$. On $`2\le R\le R_0`$ the nonempty sums have bounded parameters, and all positive scales $`V/n(d)`$ lie in a compact subinterval of $`(0,\infty)`$ because $`e\mid sg`$, $`d\mid mbc`$, $`n(a_2)\le K`$ and $`P,K\ge1`$. Ideal counting, compact support or rapid decay at infinity give uniform absolute bounds for each original and secondary sum on this interval. The finite divisors, rows and column pairs then cost $`O_{k,S,W,\nu,\delta}(Z^2)`$ in total, using $`\sum_{b,c}|w_bw_c|\ll PZ^2`$. Enlarging that constant by $`R_0^{j_0}`$ gives the claimed $`R^{-j_0}Z^2`$ error for every discarded tail. In the notation of GL (6.4) the full integrals are $`\mathcal I_1,\mathcal I_0`$. The dual excess integral, constant and secondary sum give $`-E_1,-E_2,+E_3`$, while subtraction of the direct sum gives $`+E_4,-E_5`$. Thus (9) is the sum of these signed pieces and $`\mathcal I_1-\mathcal I_0`$ over the blocks, up to the indicated error. [GL, §§6.1–6.3, (6.4)](https://arxiv.org/pdf/1112.1642v2) · [Detailed truncation estimates](archimedean.md#fixed-gcd)

**Corrected Lemma 7.2 (one squarefree-row block at fixed gcd and class).** Fix the comparison family of §2, $`W`$ as in (7), $`M,N\ge1`$, $`\nu>0`$, $`0<\delta<1/10`$, a starred $`g`$, and a class $`u`$. Assume $`P=N/n(g)\ge1`$, $`K\ge1`$ and (10). Write $`R=2MN`$ and $`\Xi=R^\delta`$. Fix a power of two $`1\le B\le K`$ and the coefficients $`w`$ from (9), of squared norm $`Z^2`$. The row block consists of $`B\lt n(a_2)\le\min(2B,K)`$, also including the unit when $`B=1`$. Write $`a_W=\kappa\widehat W(1/2)/2`$.

Define the five finite error sums as follows. In each, sum over the ordered coprime column pairs of (9) with weight $`w_b\overline{w_c}`$, $`\Psi=\beta_{bc}`$ and $`F=n(bc)`$. The dual sum also runs over $`e\mid sg`$, $`a_1\mid s`$ and starred $`a_2`$ in the block. Use $`E=n(e)`$, $`d\mid bc`$, $`V=\sqrt{EF/(M n(a_1a_2))}`$ and multiply by $`M\mu(e)\Psi(ea_1a_2)/(E\sqrt F)`$. The direct sum runs over starred $`a_2`$ in the block with $`(a_2,g)=1`$, takes $`a_1=1`$, $`d\mid sgbc`$, $`V=\sqrt{M/n(a_2)}`$, and multiplies by $`\Psi(a_2)`$. For each such tuple sum $`\mu(d)`$ times the following kernel over its indicated divisors, writing $`v_d=V/n(d)`$. The integral terms use $`a_Wv_d`$ over all divisors, with the same multipliers on each side. This fixes the signs in $`\mathcal I_1-\mathcal I_0-E_1-E_2+E_3+E_4-E_5`$.

| Term | Side | Exact restriction | Kernel |
|---|---|---|---|
| $`E_1,E_4`$ | dual, direct respectively | $`n(d)>Y'`$ | $`a_W v_d`$ |
| $`E_2`$ | dual | $`n(d)\le Y'`$ | $`-c_1`$ |
| $`E_3,E_5`$ | dual, direct respectively | $`Y\lt n(d)\le Y'`$ | $`v_d\sum_{n(j)\le L_{\rm sec}}J_\iota(v_d n(j))`$, with $`\iota=1,0`$ respectively |

For dyadic divisor scales $`D_1,D_2\in\{2^j:j\in\mathbf Z_{\ge0},\ 2^j\le2P\}`$ set $`D=D_1D_2`$ and

```math
\mathcal B_{D_1,D_2}=\sqrt{\mathcal L(2B,2P/D_1)\mathcal L(2B,2P/D_2)},\quad
 d_P=1+\lfloor\log_2(2P)\rfloor,\quad
 t_P=\max_{n(b)\le2P,\ b\ {\rm starred}}\tau(b).
```

Let $`I_k(x)=\#\{j:n(j)\le x\}`$ over nonzero integral ideals. Write $`d=d_1d_2`$ on the dual side and $`d=d_0d_1d_2`$ on the direct side, with $`d_0\mid sg`$, $`d_1\mid b`$ and $`d_2\mid c`$. Put $`u_0=n(d_0)`$ on the direct side. The maximum below is over $`D_1,D_2`$ and $`e\mid sg`$ (dual) or $`d_0\mid sg`$ (direct) satisfying the row of the table. Its range tests are necessary for the exact restrictions because $`D\le n(d_1d_2)<4D`$. Set an empty maximum to zero.

| Term | Weight $`\omega_i`$ | Range in the maximum |
|---|---|---|
| $`E_1`$ | $`\Lambda_B/\sqrt{ED}`$ | $`4D>Y'`$ |
| $`E_2`$ | $`M\sqrt D/(PE)`$ | $`D\le Y'`$ |
| $`E_3`$ | $`\Lambda_B/\sqrt{ED}`$ | $`4D>Y,\ D\le Y'`$ |
| $`E_4`$ | $`\Lambda_B/(u_0\sqrt D)`$ | $`4u_0D>Y'`$ |
| $`E_5`$ | $`\Lambda_B/(u_0\sqrt D)`$ | $`4u_0D>Y,\ u_0D\le Y'`$ |

Put $`h_i=2^{|S|}`$ for $`i=1,2,3`$ and $`h_i=1`$ for $`i=4,5`$. Put $`l_i=1`$ for $`i=1,2,4`$ and $`l_i=I_k(L_{\rm sec})(1+\log R)^{r_\infty-1}`$ for $`i=3,5`$. There is a constant $`C_{k,S,W}`$, independent of the block, the coefficients, the chosen generators and the scale parameters, such that for $`i=1,\ldots,5`$,

<a name="eq-12a"></a>

```math
|E_i(B)|\le C_{k,S,W}\,h_i\,\tau(sg)\,d_P^2\,t_P^2\,l_i\,Z^2
             \max\bigl(\mathcal B_{D_1,D_2}\, \omega_i\bigr).\qquad(\text{12a})
```

Here $`h_i`$ counts the possible $`a_1`$, $`\tau(sg)`$ counts the choices of the single fixed divisor $`e`$ or $`d_0`$, and $`d_P^2`$ counts the ordered scale pairs. The factor $`t_P^2`$ bounds the choices of the two divisors of one column in each squared sum. In particular $`d_P^2=O((1+\log R)^2)`$. The factor $`l_i`$ counts the secondary ideals and bounds the kernel or its Fourier integral. There is no sum over $`B`$ in (12a).

An explicit choice of the constant in (12a) uses only the following input norms. Fix a smooth cut-off $`\varphi=1`$ on $`[0,\log4]`$ supported in $`[-1,\log4+1]`$. Put

```math
C_{\rm id}=\sup_{x\ge1}I_k(x)/x,\quad
 C_J=\max_{\iota=0,1;\ 0\le j\le2}\ \sup_{x>0}
 \frac{|(x\partial_x)^jJ_\iota(x)|}{(1+\max(0,-\log x))^{r_\infty-1}},\quad
 C_\varphi=\max\left(1,\frac{5\|\varphi\|_1/4+\|\varphi'\|_1+\|\varphi''\|_1}{\pi}\right).
```

Ideal counting and (A6) give finite $`C_{\rm id},C_J`$. One may take

```math
C_{k,S,W}=2C_{\rm id}\max\left\{|a_W|,|c_1|,
 C_\varphi C_J (3/2+\log(2/\lambda_S))^{r_\infty-1}\right\}.
```

For every $`\eta>0`$, putting $`m_i=M/P`$ on the dual side and $`m_i=1`$ on the direct side gives

<a name="eq-12"></a>

```math
|E_i(B)|\ll_{k,S,W,\eta} R^\eta \Xi^3 Z^2\max_{D_1,D_2}
    \left[\mathcal B_{D_1,D_2}\min\{m_i\sqrt D,\Lambda_B/\sqrt D\}\right].\qquad(\text{12})
```

*Proof.* For columns $`b,c`$ with $`(b,c)=1`$, allocate $`d'\mid bc`$ uniquely as $`d_1d_2`$, $`d_1\mid b,\ d_2\mid c`$, and use $`D_i\le n(d_i)<2D_i`$. After the allocation, impose coprimality by inserting $`\sum_{r\mid(b,c)}\mu(r)`$ in the unrestricted pair sum. Write $`a=a_2`$ for the starred row in this estimate, fixing $`a_1`$ on the dual side. For good rows $`\beta_{d_1x}(a)=\beta_{d_1}(a)\beta_x(a)`$ on the original support, since $`(d_1,x)=1`$. Thus the coefficient of $`x`$ is $`v_{d_1x}\mathbf1_{r\mid d_1x}`$ on the first side, with the original support retained. The condition permits $`r`$ to meet $`d_1`$. For each block sum absolute values around the pair sum at fixed row and $`d'`$. Apply the triangle inequality over the splits and $`r`$, retaining $`(d_1,d_2)=1`$. For fixed $`B,e`$ on the dual side or $`B,d_0`$ on the direct side, set $`h_d=n(d_1d_2)`$ or $`h_d=n(d_0)n(d_1d_2)`$ respectively. The joint indicator $`I=I(d_1,d_2)`$ retains $`(d_1,d_2)=1`$ and the exact range $`h_d>Y'`$ in $`E_1,E_4`$, $`h_d\le Y'`$ in $`E_2`$, or $`Y\lt h_d\le Y'`$ in $`E_3,E_5`$. The thresholds are independent of $`b,c`$. First retain only dyadic blocks meeting this range and bound the remaining weights on its support, using the Fourier separation below for $`E_3`$. Write $`F_1=\sum_x v_{d_1x}\mathbf1_{r\mid d_1x}\beta_x(a)`$, with the first column phase included in $`v`$ at fixed Fourier frequency when needed. Define $`F_2`$ with $`d_2`$ and the second coefficient vector. Factors $`\beta_{d_i}(a)`$ have absolute value at most one. Cauchy–Schwarz over $`(a,r,d_1,d_2)`$ gives

```math
\sum I|F_1 F_2|\le \bigl(\sum I|F_1|^2\bigr)^{1/2}\bigl(\sum I|F_2|^2\bigr)^{1/2}
 \le \bigl(\sum |F_1|^2\bigr)^{1/2}\bigl(\sum |F_2|^2\bigr)^{1/2}.
```

The last step uses positivity, so no factorisation of the constraint on the product $`n(d_1d_2)`$ is required. The first unrestricted sum of squares is at most

```math
O_k(D_2)\mathcal L(2B,2P/D_1)\sum_b\tau(b)^2|v_b|^2 ,
```

since $`d_2`$ has at most $`2C_{\rm id}D_2`$ choices and $`r,d_1`$ are divisors of $`b`$. The second bound interchanges 1 and 2. The geometric mean gives $`O_k(t_P^2\sqrt D\,\mathcal B_{D_1,D_2}\|v\|_2\|v'\|_2)`$, after taking out a uniform bound for the other weights. [GL, divisor ranges in §§6.2–6.3](https://arxiv.org/pdf/1112.1642v2) · [Heath-Brown, Lemma 10](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf) · [GL, Lemma 7.1](https://arxiv.org/pdf/1112.1642v2)

On the dual side take $`d=d'\mid bc`$ and use (2) with $`h=ea_1`$. In the constant term the coefficient is $`v_b=w_b\vartheta_b(ea_1)/\sqrt{n(b)}`$, so $`\|v\|_2^2\le Z^2/P`$. The outer coefficient $`M/E`$ gives the $`E_2`$ weight. On the other two dual terms $`MV/(E\sqrt F)=\sqrt{M/n(a_1a_2)}/\sqrt E`$, while $`1/n(d)\le1/D`$. On the direct side split $`d=d_0d'`$ uniquely since $`(sg,bc)=1`$. The weight before divisor separation is $`V/n(d)\ll \Lambda_B/(u_0D)`$ and it is $`u_0 n(d')`$ that enters the thresholds. These give all five ranges, with $`D\le n(d')<4D`$. The sum over fixed divisors, the squarefree $`S`$-part and the ordered scale pairs gives the counts in (12a). [GL, §7.1, proof of Lemma 7.2](https://arxiv.org/pdf/1112.1642v2) · [Heath-Brown, §5, the bound following (16)](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf#page=22)

There are $`I_k(L_{\rm sec})\ll_{k,S}\Xi^2`$ secondary indices. In $`E_5`$ the transform is independent of the columns. In $`E_3`$ it is $`J_1(C_1e^{y/2})`$ with $`y=\log(n(b)n(c)/P^2)\in[0,\log4]`$ and $`C_1=n(j)P\sqrt{E/(Mn(a_1a_2))}/n(d)`$. Since $`n(d)\le2V_0\Xi`$ on the middle range, $`C_1\ge\lambda_S/(2\Xi)`$. On the support of $`\varphi`$, $`x=C_1e^{y/2}\ge e^{-1/2}\lambda_S/(2\Xi)`$. Thus $`1+\max(0,-\log x)\le(3/2+\log(2/\lambda_S))(1+\log R)`$. For $`f(y)=\varphi(y)J_1(C_1e^{y/2})`$, Fourier inversion with phase $`e^{iy\xi}`$ costs at most $`(\|f\|_1+\|f''\|_1)/\pi`$ in absolute value, by splitting at $`|\xi|=1`$ and integrating by parts twice on the tails. Each derivative of the kernel contributes $`\tfrac12 x\partial_x`$, so the product rule gives exactly the bound $`C_\varphi C_J[(3/2+\log(2/\lambda_S))(1+\log R)]^{r_\infty-1}`$ for the integral of the normalised absolute Fourier coefficient. The phases $`(n(b)/P)^{i\xi}`$ and $`(n(c)/P)^{i\xi}`$ separate. The same bound applies directly to $`J_0`$ since $`v_dn(j)\ge\lambda_S/(2\Xi)`$ on its middle range. This proves (12a). To pass to (12), use $`d_P^2\ll(1+\log R)^2`$, $`n(sg)\le n(s)N`$ and the divisor bound at $`sg`$ and at $`n(b)\le 2P`$. Together $`h_i\tau(sg)d_P^2t_P^2(1+\log R)^{r_\infty-1}\ll_{k,S,\eta}R^\eta`$. In the $`E_2`$ range one has $`M\sqrt D/(PE)\ll \Xi \Lambda_B/\sqrt D`$. The lower dual ranges give $`\Lambda_B/\sqrt{ED}\ll \Xi(M/P)\sqrt D`$. The lower direct ranges give $`\Lambda_B/(u_0\sqrt D)\ll \Xi\sqrt D`$. These are the second bounds required by the minimum. [Mellin bounds (A5)–(A6) and Fourier separation](archimedean.md#fixed-gcd)

<a name="sec-5"></a>

## 5. The main terms, Proposition 5.2 and the iteration

For $`1<\alpha\le2`$ let $`(\mathcal E_\alpha)`$ mean $`\mathcal L_{\rm dy}(X,Y)\ll_{\alpha,\eta}(2XY)^\eta(X+Y^\alpha)`$ for $`X,Y\ge1`$ and every $`\eta>0`$. Start with $`\alpha=2`$. Enlarge the row sum by $`W(n(a)/X)`$ over all good ideals before opening the square. For different starred columns $`b,c`$ set $`j=(b,c)`$ and $`v=bc/j^2\ne1`$. On good ideals the pointwise product is $`\mathbf1_{(a,j)=1}\beta_v(a)`$. Indeed the repeated local factors give precisely the zeros at $`j`$, and $`x_bx_c/x_v`$ is a square. The primitive conductor norm of $`\beta_v`$ is $`O_{k,S}(n(v))\ll Y^2`$, and $`\beta_v`$ is nonprincipal since its tame conductor is $`v`$. Möbius inversion over $`sj`$ and (7) bound the off-diagonal kernel by $`O_\eta(Y^{1+\eta})`$, including scaled sums whose conductors meet the Möbius divisor (these have coefficient zero). The diagonal is $`O(X)`$. Since $`(\sum|z_b|)^2\ll_k Y\|z\|_2^2`$, this proves $`(\mathcal E_2)`$. This argument for the auxiliary family replaces the assertion about distinct columns in the proof of GL Lemma 4.2.

Transposition preserves the squared operator norm. Partition the transposed output by $`\ell`$, absorb the reciprocity sign into the input vector on each part and use common zeros at common primes. This gives $`\mathcal L_{\rm dy}(X,Y)\le |\mathcal V_S| \mathcal L_{\rm dy}(Y,X)`$, as in GL Lemma 4.5. Dyadically subdividing both full cut-offs, applying Cauchy–Schwarz to the column intervals and summing the row intervals costs at most powers of $`\log(2XY)`$. The unit row and column cost $`O_k(X+Y)`$. Hence $`(\mathcal E_\alpha)`$ implies

<a name="eq-13"></a>

```math
\mathcal L(X,Y)\ll_{\alpha,\eta}(2XY)^\eta (Y+X^\alpha)\qquad(X,Y\ge1).\qquad(\text{13})
```

In each nonempty divisor block $`2P/D_i\ge1`$. Substitution into (12) bounds $`\mathcal B_{D_1,D_2}`$ by $`O(R^\eta)(B^\alpha+B^{\alpha/2}\sqrt P+P/\sqrt D)`$. On multiplying by $`q_D=\min(m_i\sqrt D,\Lambda_B/\sqrt D)`$ the first and third terms are bounded by $`\Lambda_B B^\alpha`$ and $`m_iP`$. The middle term is bounded by their geometric mean since $`q_D\le\sqrt{m_i \Lambda_B}`$. Thus $`m_iP`$ is $`M`$ or $`P`$. There are at most $`1+\lfloor\log_2 K\rfloor`$ row blocks. The error estimates summed over $`B\le K`$ cost

```math
O_{\alpha,\rho}(R^\rho)Z^2(M+P+\sqrt M K^{\alpha-1/2}).
```

Here and below choose $`\delta,\eta`$ sufficiently small for any prescribed $`\rho>0`$. This is where the $`G`$ in the coefficient estimate is absorbed by the shorter column length.

**Cancellation with the divisors of $`g`$ fixed.** Write $`\Phi(a)=\prod_{p\mid a}(1-1/n(p))`$. The integral in (11) has divisor factor $`\Phi(mbc)`$. On the dual side the $`S`$-parts of $`e`$ and $`a_1`$ combine at each $`p\mid s`$ to $`(1-\Psi(p)/\sqrt{n(p)})(1+\Psi(p)/\sqrt{n(p)})=1-1/n(p)`$. Both integrals in (8) have the same half-moment. For a fixed pair, after factoring out $`\kappa\widehat W(1/2)\sqrt M\,\Phi(s)\Phi(b)\Phi(c)/2`$, the difference of the main terms summed over $`B`$ is

<a name="eq-14"></a>

```math
\sum_{n(a)\le K}^{\ast}\frac{\Psi(a)}{\sqrt{n(a)}}\sum_{e\mid g}\frac{\mu(e)\Psi(e)}{\sqrt{n(e)}}
 -
 \Phi(g)\sum_{\substack{(h,g)=1\\ n(h)\le K}}^{\ast}\frac{\Psi(h)}{\sqrt{n(h)}}
 =
 -\sum_{d,e\mid g}\mu(e)
 \sum_{\substack{(h,g)=1\\ n(h)\le K\lt n(hd)}}^{\ast}
                      \frac{\Psi(hde)}{\sqrt{n(hde)}}.\qquad(\text{14})
```

Indeed in the first sum write $`a=hd`$, $`d=(a,g)`$. In the second expand $`\Phi(g)=\sum_{d,e\mid g}\mu(e)\Psi(de)/\sqrt{n(de)}`$ using the same prime-by-prime identity, since $`(g,bc)=1`$. For fixed $`d,e`$ the surviving denominator exceeds $`\sqrt K`$ and depends only on the row. Put $`\Phi(b)\vartheta_b(de)`$ into each column by (2). Insert $`\sum_{r\mid(b,c)}\mu(r)`$ in the signed pair sum. Apply the row weight bound *after* forming each resulting squared column sum, then enlarge the $`h`$-range to the starred cut-off $`K`$. The sum over $`r`$ of the squared norms of the coefficient vectors is at most $`\sum_b\tau(b)|w_b|^2`$ and $`(d,e)`$ have $`\tau(g)^2`$ choices. Thus before absorbing divisor bounds, the multiplicity factor here is at most $`\tau(g)^2t_P`$. Consequently the main terms contribute

```math
\ll R^\eta Z^2\sqrt{M/K}\,\mathcal L(K,2P)
 \ll_{\alpha,\rho} R^\rho Z^2(\sqrt M K^{\alpha-1/2}+P\sqrt{M/K}).
```

Assuming $`(\mathcal E_\alpha)`$, the resulting fixed-gcd replacement of GL Proposition 5.2 throughout (10) is

<a name="eq-15"></a>

```math
|\Sigma|\ll_{k,S,W,\alpha,\nu,\rho} R^\rho Z^2
                (M+P+\sqrt M K^{\alpha-1/2}+P\sqrt{M/K}).\qquad(\text{15})
```

For $`P<1`$ the only possible reduced column is the unit and the diagonal costs $`O(M)Z^2`$. For $`P\ge1`$, $`K<1`$, condition (10) implies $`P^2\le N^2\le M`$. There is then no restriction on the squarefree part, so inversion over $`sg`$ and (7) cost $`O(R^\eta P)`$ per pair, or $`O(R^\eta P^2)Z^2`$ in total. These cover the remaining cases of (15). Compared with GL Proposition 5.2, (15) uses $`P`$ and dispenses with $`G^4`$. This is a statement about the comparison family. The theorem for arbitrary indices follows through (5)–(6) without asserting (15) for the unmodified matrix of every abstract family. [GL, Proposition 5.2 and Lemma 7.3](https://arxiv.org/pdf/1112.1642v2) · [Eisenstein main terms in Lean](../../Masullo/QRH/MeanSquare/SieveMainTerm.lean)

**Summing the gcds.** For $`K\le M`$, every starred dyadic row $`a\sim M`$ has $`\mathop{\mathrm{sf}}_S(a)=n(a)>K`$. Majorise by the nonnegative smoothed sum over good rows with $`\mathop{\mathrm{sf}}_S(a)>K`$, apply Cauchy–Schwarz over the $`|\mathcal V_S|`$ column classes and open the square in each class. The result is bounded by $`|\mathcal V_S|\sum_{g,u}|\Sigma|`$. Before taking the supremum over $`z`$ use $`\sum_{g,u}Z_{g,u}^2=\sum_b\tau(b)|z_b|^2`$ (include every divisor of each original column). Equation (15) therefore holds as a bound for $`\mathcal L_{\rm dy}(M,N)`$ with $`P`$ replaced by $`N`$ and $`Z^2`$ removed. When $`M\ge NR^\nu`$, choose $`K=N^2R^\nu/M`$, which is $`2^\nu`$ times the lower endpoint of (10). The hypothesis $`M\ge NR^\nu`$ gives $`K\le M/R^\nu\le M`$, so this choice also satisfies GL's smaller upper endpoint. Then $`N\sqrt{M/K}\le M`$ and $`\sqrt M K^{\alpha-1/2}=N^{2\alpha-1}M^{1-\alpha}R^{\nu(\alpha-1/2)}`$. If $`M\lt NR^\nu`$, use $`(\mathcal E_\alpha)`$ and $`N^\alpha=N^{2\alpha-1}M^{1-\alpha}(M/N)^{\alpha-1}`$. Choosing $`\nu,\rho`$ small yields

<a name="eq-16"></a>

```math
\mathcal L_{\rm dy}(M,N)\ll_{\alpha,\eta} R^\eta(M+N+N^{2\alpha-1}M^{1-\alpha}) \quad(\eta>0).\qquad(\text{16})
```

**Enlarging a row shell.** For $`\lambda\ge C_{k,S}\log(2XN)`$ one has $`\mathcal L_{\rm dy}(X,N)\ll \mathcal L_{\rm dy}(\lambda X,N)`$. Split the rows at $`3X/2`$. On the lower half choose a good prime of norm in $`(\lambda,4\lambda/3]`$ and on the upper half use $`(2\lambda/3,\lambda]`$. For $`p\nmid a`$ multiplication by $`p`$ sends that half injectively to the new starred shell. With coefficients $`z_b\beta_b(p)`$, the sum at $`pa`$ reproduces the original columns $`p\nmid b`$ because their factors square to 1. For a unit vector their squared sums are bounded by $`\mathcal L_{\rm dy}(\lambda X,N)`$. Restoring $`p\mid b`$ costs a factor 2 on that bound and at most $`2 \mathcal L_{\rm dy}(X,N)\sum_{b:p\mid b}|z_b|^2`$. Average separately on each prime interval. The omitted rows $`p\mid a`$ cost their actual row energy. Every row or column has $`O(\log(2XN)/\log \lambda)`$ prime divisors from either interval, each of which contains $`\gg_{k,S}\lambda/\log \lambda`$ good primes by the prime ideal theorem. Summing the halves bounds both averaged losses by $`O_{k,S}(\log(2XN)/\lambda)\mathcal L_{\rm dy}(X,N)`$. Taking $`C_{k,S}`$ large absorbs them. [Heath-Brown, Lemma 9](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf) · [GL, Lemma 4.4](https://arxiv.org/pdf/1112.1642v2)

Put $`T_0=N^{2-1/\alpha}`$. If $`T_0\lt C_{k,S}M\log R`$, the last term in (16) is $`T_0^\alpha M^{1-\alpha}\ll M\log^\alpha R`$. Otherwise enlarge $`M`$ to $`T_0`$, where that term equals $`T_0`$. Since $`N\le T_0\le N^2`$, rescaling the arbitrary $`\eta`$ gives $`(\mathcal E_{2-1/\alpha})`$. Starting at $`\alpha=2`$ gives $`\alpha_j=1+1/(j+1)`$. For the required $`\varepsilon`$ take $`j`$ with $`1/(j+1)<\varepsilon/3`$ and use smaller exponents for the final dyadic estimate and its subdivision. This proves the full-cut-off comparison estimate used in §3 and completes the proof of (1). The only reciprocity group appearing *inside* the iteration is the field-fixed $`\mathcal V_S`$. The target-family factor $`L`$ is paid just once, outside it. In particular, if the canonical sieve constant is $`B_{k,S,\varepsilon}`$, one permissible constant multiplying $`L`$ in (1) is $`2^{2s_0}|\mathcal V_S|\,|T|\,\zeta_k(1+2\varepsilon)B_{k,S,\varepsilon}`$, with $`s_0`$ as in (4).

<a name="sec-6"></a>

## 6. Which properties are necessary? Which families are covered?

- **A uniform family parameter.** The rank-one example in §1 rules out deleting all family dependence from (1). If the prime product requirement is dropped entirely, the constant family $`\chi_b=1`$ already violates the fixed-family estimate with a single reciprocity colour. If reciprocity alone is dropped, fix $`p=3`$ over $`\mathbf Q`$ with $`\mathfrak c=(4)`$, take classes $`(v_p(b)\bmod2,b\bmod4)`$, and use the trivial character for $`p\mid b`$ and the usual Kronecker character otherwise. Coprime equal-class indices both avoid $`p`$, so the full product-conductor axiom holds. A positive density of the columns are trivial, disproving even a fixed-family sieve by taking coefficients on these columns. These examples establish a role for each prime test. Necessity of every instance of the tests, and sharpness of the dependence on $`L`$, remain open here.
- **Injectivity and conductor support.** The deleted-prime example has repeated columns and misses conductor primes of its index. It satisfies (1) for each fixed family. Conversely (5) implies bounded multiplicity and $`n(f_b)\asymp_{k,\mathfrak c,\mathcal F}n(b)`$ for *each* family. Indeed at odd primes outside $`S`$ the ramified primes of $`\delta\beta_t`$ form the symmetric difference of those of $`\mathfrak d_\delta`$ and $`t`$. The $`S`$-conductor ranges over a bounded set of divisors. There are finitely many parts, hence finitely many $`\mathfrak d_\delta`$. These deductions give no field-uniform comparison of the two norms.
- **A conductor ceiling in terms of the group alone.** Over $`\mathbf Q`$ with modulus 4 fix $`p=5`$ and let $`q\equiv1\bmod4`$ vary among primes distinct from 5. Exchange $`p,q`$ in each odd squarefree index $`b`$ by an involution $`\sigma`$ and use the ordinary primitive character of $`\sigma(b)`$. For $`n=p^i q^j t`$, $`(t,pq)=1`$, the class $`(i\bmod2,j\bmod2,t\bmod4,(t/p),(t/q))`$ is multiplicative on all odd integers, of group size at most 32. On coprime indices zeros are simultaneous because $`\sigma`$ is an involution. For a nonzero pair all the small-prime Jacobi factors are determined by these coordinates via ordinary quadratic reciprocity, and the two rough factors have the usual mod-4 reciprocity sign. Coprime equal-class squarefree indices lack both $`p`$ and $`q`$ and are equal modulo 4, so their primitive product has conductor their product. Yet the column of index 5 has conductor $`q`$. Thus even a uniform bound for $`|G|`$ need not give a uniform upper conductor ratio. [Computation of the reciprocity sign](structure.md#consequences)
- **Multiplicativity in the index.** Over $`\mathbf Q`$, $`\mathfrak c=(8)`$, take $`\chi_b=\mathop{\mathrm{prim}}(\beta_b\eta^{f(b)})`$ with the usual positive Kronecker character $`\beta_b`$, $`\eta=(8/\cdot)`$ and $`f(b)=\mathbf1_{b\equiv3\bmod8}`$. The extra reciprocity signs depend only on the two residues modulo 8 and the twists cancel in each equal-class product. The unit character is trivial. But at row 3, $`\chi_{35}(3)=+1`$ while $`\chi_5(3)\chi_7(3)=-1`$. This is an example with exact tame conductor and injective indexing. No multiplicativity or global choice of generators is required of the target. [Twisted Kronecker characters](structure.md#consequences)
- **The local evaluation.** The example of norms 31 and 43 at $`\lambda`$ disproves the use of usual ramified ideal values in the coefficient in GL's proof of Lemma 7.2(ii). Formula (2) states what a direct fixed-gcd proof needs. The general comparison also avoids having to assign such a coefficient for every composite column of the abstract family. The missing $`G`$ from the squared coefficient norm later in that proof remains a separate error. [Local example](examples.md#eisenstein) · [Reduced coefficient norm in §4, (12a)](#eq-12a)

| Family | Verification for (1) |
|---|---|
| Heath-Brown over $`\mathbf Q`$ | The positive odd squarefree $`b`$ gives the fundamental character of $`b`$ or $`4b`$, with conductor $`b`$ away from 2. On odd rows it equals $`(b/a)`$. The mod-4 reciprocity law and the equal-class product give Definition 1. |
| Onodera over $`\mathbf Q(i)`$ | Unique primary generators modulo $`(1+i)^3`$ supply a multiplicative Kummer family. Its conductor away from $`1+i`$ is the squarefree ideal $`b`$. Dyadic squareclasses supply reciprocity and the equal-class conductor. Splitting element associates into the four units gives the element version, including any restriction to associates congruent to 1 modulo 2. |
| Fisher–Friedberg over a number field | In the number-field construction, $`b=(x)Eg^2`$, $`(m_E)\mathcal O_S=E\mathcal O_S`$, so $`xm_E`$ has valuation of the parity of $`b`$ outside $`S`$. The primitive conductor there is $`b`$. Narrow ray classes modulo squares give reciprocity, and equal classes make the ratio of radicands locally square at the excluded places. Totally positive radicands give GL's trivial infinite type. The conductor-ordered corollary also covers arbitrary fixed choices of real signs. |
| Eisenstein, $`\mathfrak c=(72)`$ | The primitive conductor on a starred column is $`b\lambda^{\mathbf1_{n(b)\equiv3\bmod4}}`$. The class of the primary generator modulo 4 gives reciprocity and conductor $`bc`$ for the primitive product of coprime equal-class columns. Formula (2) explains how its ramified evaluations are handled. |

The four local calculations give the unit conventions and the role of the narrow class group. For the Gaussian sum we use David–Dunn–Hamieh–Lin’s formulation of Onodera’s Theorem 1. [Family calculations](examples.md) · [Heath-Brown, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf#page=3) · [David–Dunn–Hamieh–Lin, Theorem 5.1](https://mypage.concordia.ca/mathstat/cdavid/PAPERS/2023-DDHL.pdf#page=17) · [Onodera](https://doi.org/10.7169/facm/1254330160) · [Chinta–Friedberg–Hoffstein, §2, Proposition 2.1 and Lemma 2.2](https://chinta.ccny.cuny.edu/publ/cfh1.pdf#page=5) · [GL, §2](https://arxiv.org/pdf/1112.1642v2)

Narrow class group generators in §2 avoid assuming that ordinary units realise all real sign patterns.

<a name="sec-7"></a>

## 7. Numerical checks and scope

Exact calculations over $`\mathbf Q`$ test the transfer identity (6), including zeros at ramified primes. Mellin inversion tests the residue in (8) at three scales in two quadratic and two cubic fields, one of mixed signature. Fixed-gcd sums over $`\mathbf Q`$ and $`\mathbf Q(\sqrt5)`$ test the cut-offs in (9), cancellation in (15), and the sign of the dual residue by omitting it in a second calculation. [Transfer checks](check_structure.py) · [Residue checks](check_archimedean.py) · [Fixed-gcd checks](check_fixed_gcd.py)

The general result proved here concerns the quadratic order and squarefree rows and columns. The fixed-gcd estimate was proved for the comparison family. The comparison argument settles the abstract-family sieve without establishing GL Lemma 7.2 or Proposition 5.2 as printed for an arbitrary indexing. The best dependence on the reciprocity data, and an analogue of the transfer in higher order, remain separate questions.
