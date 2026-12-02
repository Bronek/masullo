# The half-power in Goldmakher–Louvel’s Corollary 1.2

**GL’s Corollary 1.2 is false for a single fixed family.** A Gaussian quadratic family meets every order-four hypothesis, yet its primitive squares are all principal. Twisting by a fixed quartic character $`\omega`$ gives every member exact order four and every column the same primitive square $`\omega^2`$. A separate Gaussian example shows that even when the squares do form a quadratic family, the constant cannot be uniform over families at fixed field and modulus. **BGL’s results are unaffected by either defect.** Their residue symbols retain the required ramification on taking the half-power.

GL denotes L. Goldmakher and B. Louvel, *A quadratic large sieve inequality over number fields*, arXiv:1112.1642v2. BGL denotes V. Blomer, L. Goldmakher and B. Louvel, *L-functions with n-th order twists*, arXiv:1112.1650v1.

<a name="sec-1"></a>

## 1. The corollary and its hypotheses

In GL §1, Definition 1 indexes primitive Hecke characters of trivial infinite type by squarefree integral ideals prime to $`\mathfrak c`$. Axiom (1) allows every character whose order divides $`n`$. Axiom (2), equation (1.2), requires $`\chi_a(b)=\chi_b(a)C([a],[b])`$ on coprime indices, for a homomorphism $`[\cdot]\colon I(\mathfrak c)\to G`$ to a finite group and a map $`C\colon G^2\to\mu_n`$. Axiom (3) says that for coprime equal-class indices $`\chi_a\overline{\chi_b}`$ has primitive conductor $`ab`$. GL §2 take the primitive character inducing a product.

Corollary 1.2 takes even $`n\ge 3`$ and assumes $`\mu_n\subset k`$ and an $`n`$-th order Hecke family. For every complex sequence indexed by integral ideals, every $`\varepsilon>0`$ and $`M,N\ge1`$, it asserts the bound

<a name="eq-c1"></a>

```math
\sum_{\mathrm Na\le M}^{\ast}\left|\sum_{\mathrm Nb\le N}^{\ast}
 \lambda_b\chi_b^{n/2}(a)\right|^2
\ll_{k,\mathfrak c,\varepsilon}(MN)^\varepsilon(M+N)
\sum_{\mathrm Nb\le N}^{\ast}|\lambda_b|^2 .\qquad(\text{C1})
```

Both stars restrict to squarefree ideals prime to $`\mathfrak c`$. GL give no separate proof. Remark 3 asserts that $`\{\chi_a^{n/d}\}`$ is a $`d`$-th order family for every non-trivial divisor $`d\mid n`$. Taking $`d=2`$ is the step that would permit application of Theorem 1.1. The constant there is explicitly restricted again after (4.2).

<a name="sec-2"></a>

## 2. A fixed counterexample

Take $`k=\mathbf Q(i)`$, $`\pi=1+i`$, $`\mathfrak c=(16)`$. Let $`\alpha_b`$ be the unique generator of an odd ideal $`b`$ congruent to $`1\bmod\pi^3`$. For squarefree $`b`$ take the primitive quadratic Kummer character $`\chi_b=(\alpha_b/\cdot)_2`$. Its infinite type is trivial. Colour $`b`$ by the squareclass of $`\alpha_b`$ in $`k_\pi^\times/k_\pi^{\times2}`$. This is a homomorphism to a finite group since primary generators multiply. Gaussian quadratic reciprocity is symmetric on coprime primary generators, so $`C=1`$. For coprime equal-colour $`a,b`$, the radicand $`\alpha_a/\alpha_b`$ is a dyadic square. Its valuations at odd primes are $`\pm1`$ on $`ab`$ and zero elsewhere. Its quadratic character therefore has exact conductor $`ab`$. GL allow a dyadic factor in each individual conductor. Axiom (3) concerns the quotient and does not involve $`n`$. Thus all three axioms hold also for $`n=4`$, since the character orders divide four and $`\mu_4\subset k`$. GL’s own §2 family has $`\chi_{\mathcal O}=1`$. See P. Gao and L. Zhao, arXiv:2102.02373, §2.1, between (2.1) and (2.2).

For an example of exact order four, take the Artin character $`\omega`$ of $`\mathbf Q(\zeta_{16})/k`$ sending $`5`$ to $`i`$ in its Galois group $`\langle5\rangle=\{1,5,9,13\}\bmod16`$. Frobenius at an odd prime $`p`$ sends $`\zeta_{16}`$ to $`\zeta_{16}^{\mathrm Np}`$. In particular, $`(2+i)`$ has norm $`5`$ and $`\omega((2+i))=i`$. Since $`x\equiv1\bmod16`$ implies $`\mathrm N x\equiv1\bmod16`$, $`\omega`$ factors through the ray class group $`H_{(16)}`$. Refine the colour of $`b`$ by adjoining its ray class $`r_b\in H_{(16)}`$. See J. S. Milne, *Algebraic Number Theory*, §8, (8.15) and Example 8.18, pp. 142–143.

Put $`\widetilde\chi_b=\mathop{\mathrm{prim}}(\chi_b\omega)`$. For (1), every member is primitive of trivial infinite type, with fourth power $`1`$ and primitive square $`\omega^2\ne1`$. For (2), on coprime odd indices the ratio $`\widetilde\chi_a(b)/\widetilde\chi_b(a)=\omega(r_b)/\omega(r_a)`$ depends only on the refined colours. For (3), the common twist cancels in the primitive quotient. Equal refined colours imply equal dyadic squareclasses, so its conductor is exactly $`ab`$ for every coprime equal-colour pair.

In the untwisted family every primitive square is the trivial character of conductor $`(1)`$. For example, the distinct inert primes $`(7),(23)`$ have primary generators $`-7,-23`$, both squares in $`\mathbf Q_2`$ since both are $`1\bmod 8`$. Their generators also agree modulo $`16`$, so the ray classes agree. The original quotient has conductor $`(7)(23)`$ in both families. After squaring, the quotient has conductor $`(1)`$ where (3) requires $`(7)(23)`$. Every finite colouring assigns the same colour to some two distinct primes, so (3) fails for every possible witness.

The inequality itself fails. Set $`M=N=X`$, put $`\lambda_b=1`$ on the $`P`$ odd prime ideals of norm at most $`X`$ and zero elsewhere. The prime ideal theorem gives $`P\sim X/\log X`$. On each prime row $`a`$ the primitive-square entries are all $`1`$ in the untwisted family and all $`\omega^2(a)`$ in the twisted family. The **pointwise** squares have the same respective values off the diagonal and zero on it, since the prime-to-$`\pi`$ part of the conductor of each column is its index $`b`$. In both families the off-diagonal values have modulus one and a common sign on each row. Writing $`S(X)`$ for the left side of (C1) under either convention, we have

<a name="eq-c2"></a>

```math
 S(X)\ge P(P-1)^2,\qquad X^{2\varepsilon}(2X)\sum_b|\lambda_b|^2=2X^{1+2\varepsilon}P.\qquad(\text{C2})
```

Their ratio is unbounded for $`0<\varepsilon<1/2`$, even allowing a constant for each fixed family. A single such $`\varepsilon`$ refutes Corollary 1.2, which claims every $`\varepsilon>0`$. The failure of (3) after squaring also refutes Remark 3 with $`n=4`$, $`d=2`$, even under the exact-order reading. See J.-P. Serre, *Lectures on* $`N_X(p)`$, §3.1.2, Theorem 3.1.

<a name="sec-3"></a>

## 3. The repair and its uniformity

Put $`h=n/2`$, $`\psi_b=\mathop{\mathrm{prim}}(\chi_b^h)`$. For coprime equal-class $`a,b`$, write $`\theta=\mathop{\mathrm{prim}}(\chi_a\overline{\chi_b})`$. By (3), $`\mathfrak f(\theta)=ab`$. For $`p\mid ab`$ let $`d_p`$ be the order of its character on local units. Its conductor exponent is one, so this is a character of the residue field’s multiplicative group. Powering introduces no ramification and preserves exponent one precisely where $`d_p\nmid h`$. Consequently

<a name="eq-c3"></a>

```math
\mathfrak f\bigl(\mathop{\mathrm{prim}}(\psi_a\overline{\psi_b})\bigr)
=\prod_{\substack{p\mid ab\\v_2(d_p)=v_2(n)}}p .\qquad(\text{C3})
```

This is the exact test for (3) with the given class map. It concerns inertia at **each** prime of the quotient. Global order alone cannot certify it. The $`\psi_b`$ already have trivial infinite type and order dividing two. Raising (1.2) gives the sign $`C^h`$ at nonzero entries. To use that law for primitive ideal values, check it also wherever induction restores a zero. Agreement of the original and powered conductor supports outside $`\mathfrak c`$ suffices for pointwise and primitive powers to agree on every starred row.

Once the powered characters satisfy quadratic Definition 1, equation (L1) of the quadratic sieve bounds $`\psi_b`$ with constant $`C_{k,\mathfrak c,\varepsilon}L`$. One may take $`L=|\mathop{\mathrm{im}}[\cdot]|`$. For the inherited law the sharper value is

<a name="eq-c4"></a>

```math
L=\#\bigl\{\, (C([b],u)^h)_{u\in U}: b\text{ a starred index}\,\bigr\},
\qquad U=\{u:[p]=u\text{ for infinitely many primes }p\}.\qquad(\text{C4})
```

With a different quadratic reciprocity witness one uses its classes and signs. In the untwisted example of §2 the original reciprocity sign is identically one, yet (C1) fails even with a family-dependent constant. [Uniform estimate, §1, (L1)–(L2)](linear.md#eq-l1) · [Local tests, §3, (H3)](local-axiom.md#eq-h3)

**An independent obstruction to uniformity.** Keep the same Gaussian field and modulus, with $`n=4`$. For each $`X`$ let $`T`$ be the odd prime ideals of norm at most $`X`$, let $`r(b)`$ remove their full powers from $`b`$, and take $`\chi_b`$ to be the primitive character of $`(\alpha_{r(b)}/\cdot)_4`$. As colour record the dyadic fourth-power class of $`\alpha_{r(b)}`$, $`\mathrm N r(b)\bmod8`$, and, for each $`p\in T`$, the pair
$`(v_p(b)\bmod4,\,(\alpha_{r(b)}/p)_4)`$. All coordinates are multiplicative or additive homomorphisms to finite groups. For coprime $`a,b`$, quartic reciprocity on $`r(a),r(b)`$ gives a sign determined by their norms modulo 8. All the other factors in $`\chi_a(b)/\chi_b(a)`$ are the recorded symbols at $`T`$ raised to the recorded valuations. Thus (1.2) holds. Coprime equal-colour squarefree indices both avoid $`T`$ and have the same dyadic fourth-power class. Their quotient radicand is locally a fourth power at $`\pi`$ and has valuations $`\pm1`$ at every $`p\mid ab`$. There the quartic Kummer extension is totally tamely ramified of degree four, so its character and its square both have conductor exponent one. Elsewhere outside $`\pi`$ both are unramified. This proves (3) before and after squaring. Each column has the same odd conductor support $`r(b)`$ before and after squaring, so powered reciprocity holds on starred rows as well. See Gao and Zhao, arXiv:2102.02373, §2.1.

Now $`r(b)=(1)`$ for every column of norm at most $`X`$. The same prime test forces the implied constant to be $`\gg X^{1-2\varepsilon}/(\log X)^2`$ as the family varies. This proves that some family dependence is necessary even among valid powered families. [Analogous deletion examples over the rationals, §6, (L7)](linear.md#eq-l7)

<a name="sec-4"></a>

## 4. The BGL application

In §3.2, proof of Lemma 3.5 after (3.10), BGL invoke “Corollary 1.5” of GL for $`j=n/2`$. That is the numbering of GL v1. BGL claim $`B_1^j(M,N)\ll(MN)^\varepsilon(M+N)`$ for their §2 residue-symbol family by Lemmas 2.1 and 2.3. Lemma 2.3 states exact conductor $`b_1b_2`$ for the primitive character inducing $`\chi_{b_1}^j\overline{\chi_{b_2}^j}`$, for coprime squarefree equal-class indices and **every** $`1\le j\lt n`$. This conductor statement immediately precedes the root-number formula (2.3). BGL refer to Appendix B of the earlier GL version for the conductor calculation.

The half-power conductor follows directly from the construction in BGL Appendix II. There $`S`$ contains every prime over $`n`$. For squarefree $`b`$ write $`b=(x_b)E g^n`$ with $`x_b\equiv1\bmod\mathfrak c`$ and $`(m_E)\mathcal O_S=E\mathcal O_S`$. The Artin symbol with radicand $`t_b=x_bm_E`$ acts on $`\sqrt[n]{t_b}`$. One may choose $`g`$ separately for each argument of the symbol so that $`g`$ is coprime to that argument. Changing it gives a quotient radicand locally an $`n`$-th power at $`S`$ and of valuation divisible by $`n`$ elsewhere. Its everywhere unramified character is trivial at each prime of $`S`$, so it factors through the class group of $`S`$-integers, which is trivial. Thus every choice of $`g`$ gives the same Artin character of $`t_b`$ and the same symbol value at the given argument. The $`h`$-th power of this Artin character is the quadratic character of $`\sqrt{t_b}`$. At $`p\notin S`$, $`v_p(t_b)\equiv v_p(b)\pmod n`$, so at $`p\mid b`$ the radicand has valuation one after removing a local $`n`$-th power. This gives tame inertia of order $`n`$ for $`\chi_b`$ and order two for $`\psi_b`$, hence conductor exponent one for both. At other $`p\notin S`$ both are unramified. At $`v\in S`$, $`x_b`$ is a local $`n`$-th power by the choice of $`\mathfrak c`$. Thus the **full conductor of the primitive half-power** is $`b\,\mathfrak d_E`$, where $`\mathfrak d_E\mid\mathfrak c`$ is the product of the local quadratic conductor factors of $`m_E`$ at $`S`$. In an equal-class quotient the representative $`E`$ is the same, so the $`S`$-parts cancel and the full conductor is $`ab`$. Total imaginarity gives trivial infinite type.

BGL’s pointwise and primitive powers thus agree on all starred rows, including their common zeros when $`(a,b)\ne(1)`$. Lemma 2.1 gives reciprocity on $`R_{\mathfrak c}=H_{\mathfrak c}\otimes\mathbf Z/n\mathbf Z`$. Equivalently, for coprime indices the quadratic Hilbert product formula gives the powered sign $`C([a],[b])^h=\prod_{v\in S}(m_{E_a},m_{E_b})_{v,2}`$, which depends only on the two classes. Outside $`S`$, valuations differing by multiples of the even integer $`n`$ give the same quadratic symbols. Reversing the orientation inverts the sign, and every quadratic sign equals its inverse. Thus $`L\le|R_{\mathfrak c}|\le|H_{\mathfrak c}|`$, bounded at fixed field and modulus.

BGL’s $`B_1^h`$ uses the transposed matrix on dyadic intervals. Duality and the symmetry of $`M+N`$ give their estimate. It supplies $`(E_\alpha)`$ directly in the half-power case. BGL’s statement that “(3.10) holds in all cases” also asserts an estimate for the unrestricted-row norm $`B_2^h`$. The half-power argument gives the $`B_1^h`$ estimate, which suffices for the recursion. The higher-order sieve (Theorem 1.3), subconvexity (Theorems 1.1–1.2), and the moment, non-vanishing and zero-density applications (Corollaries 1.4–1.6) therefore retain the quadratic input they use.

[Residue symbols and their conductor, §4, (H4)](local-axiom.md#eq-h4) · [Formal hypotheses](../../CREDITS.md#even-order-hecke-families)
