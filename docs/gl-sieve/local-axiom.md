# A local criterion for the half-power sieve

GL’s axiom (3) for the primitive half-powers and the given class map is equivalent to the quotient test (P). For a family with exact conductor support (S), the on-index test (O) implies (P). Without (S), both characters can have quartic inertia at an index prime while their quotient has quadratic inertia. The sieve itself follows from the weaker recurrent-prime test (R). BGL’s residue-symbol family satisfies all four conditions.

GL denotes L. Goldmakher and B. Louvel, *A quadratic large sieve inequality over number fields*, arXiv:1112.1642v2. BGL denotes V. Blomer, L. Goldmakher and B. Louvel, *L-functions with n-th order twists*, arXiv:1112.1650v1.

<a name="sec-1"></a>

## 1. The exact conductor test

Fix an even $`n\ge4`$, $`\mu_n\subset k`$, an order-$`n`$ GL family and a witness $`([\cdot],C)`$ for Definition 1. Put $`h=n/2`$, $`s=v_2(n)`$ and $`\psi_b=\mathop{\mathrm{prim}}(\chi_b^h)`$. Let $`I_{b,p}`$ be the restriction of $`\chi_{b,p}`$ to $`U_p=\mathcal O_{k_p}^{\times}`$. Call an index starred if it is squarefree and prime to $`\mathfrak c`$. Call a pair eligible if $`a,b`$ are starred, coprime to one another and of the same class. Local quotients are taken as characters of $`k_p^\times`$. See GL §1, Definition 1 and (1.2), and §2.

Let $`U`$ be the set of colours attained by infinitely many primes outside $`\mathfrak c`$. A prime $`q\nmid\mathfrak c`$ is recurrent if $`[q]\in U`$. The conditions below concern the original family.

- **(O), the on-index test.** For every starred $`b`$ and every $`p\mid b`$, $`v_2(\mathop{\mathrm{ord}} I_{b,p})=s`$.
- <a name="eq-r"></a> **(R), the recurrent-prime test.** For every recurrent prime $`q`$, $`v_2(\mathop{\mathrm{ord}} I_{q,q})=s`$.
- **(S), exact support.** For every starred $`b`$ and $`p\nmid\mathfrak c`$, $`p\mid\mathfrak f(\chi_b)`$ if and only if $`p\mid b`$.

**Proposition.** The primitive half-powers satisfy (3) for the given classes if and only if every eligible pair satisfies the quotient test (P) at every $`p\mid ab`$.

<a name="eq-p"></a>

```math
 v_2\!\left(\mathop{\mathrm{ord}}(I_{a,p}I_{b,p}^{-1})\right)=s .\qquad(\text{P})
```

Indeed, original (3) says that $`J_p=I_{a,p}I_{b,p}^{-1}`$ is trivial off $`ab`$, and at $`p\mid ab`$ is a nontrivial character of $`U_p/(1+\mathfrak p)\simeq\kappa(p)^\times`$. The powered quotient restricts to $`J_p^h`$. Its conductor is precisely the product of the $`p\mid ab`$ where $`I_{a,p}^h\ne I_{b,p}^h`$. Since $`\mathop{\mathrm{ord}}(J_p)\mid n`$, these are precisely the primes passing (P). Failure at even one eligible prime removes that prime from the conductor.

Eligibility rules out common prime divisors of $`a,b`$. At primes of $`\mathfrak c`$ the original quotient is already unramified, even when its factors are wildly ramified. At an odd residue characteristic $`\ell\mid n`$, each column’s principal-unit image is an $`\ell`$-group of order dividing $`h`$, so its half-power on units factors through the residue field. Original (3) already makes the quotient tame at every $`p\mid ab`$.

At a dyadic $`p\mid ab`$ with residue field of size $`2^f`$, original (3) requires $`1<\mathop{\mathrm{ord}}J_p\mid\gcd(n,2^f-1)`$. This order is odd, so $`J_p^h=1`$. Such eligible pairs obstruct powered (3) and can occur only if $`\gcd(n,2^f-1)>1`$. In particular, original (3) already precludes them when $`n`$ is a power of two. Placing all dyadic primes in $`\mathfrak c`$ also precludes them.

At $`p\mid b`$ of odd residue characteristic $`\ell`$, (O) makes $`I_{b,p}^h`$ the unique nontrivial quadratic character of $`U_p`$, since the principal units are pro-$`\ell`$ and $`\kappa(p)^\times`$ is cyclic. Thus, under (O), the exact additional requirement for an eligible partner $`a`$ at this prime is $`I_{a,p}^h=1`$. The unpowered $`I_{a,p}`$ may have any order dividing $`h`$.

Under (S), an eligible partner $`a`$ has $`I_{a,p}=1`$ at each $`p\mid b`$. Thus (P) amounts to (O) restricted to the primes of indices in eligible pairs. Imposing (O) everywhere also preserves each column’s conductor support outside $`\mathfrak c`$, so the primitive powers inherit (1.2) with sign $`C^h`$, including the starred zero entries.

The Gaussian $`\omega`$-twist has colouring factoring through $`H_{(16)}`$. Indeed, primary generators of ideals in the same ray class have ratio in $`1+16\mathcal O_{k_{(1+i)}}`$, whose elements are squares by Hensel’s lemma. The twist satisfies (S) and fails (O) because $`\omega`$ is unramified at every odd prime, so at $`p\mid b`$ the inertia still has order two whereas (O) requires order four. [Gaussian twist, §2, (C2)](cor12.md#sec-2)

The quartic deletion example satisfies (P) while failing both (S) and (O). Its original and powered families satisfy (3), although indices supported on the deleted primes give trivial characters. If (S) holds for the *powered* columns, their conductors recover their indices outside $`\mathfrak c`$, so the quadratic conductor-ordered sieve gives a family-independent constant. [Deletion example, §3](cor12.md#sec-3) · [Conductor ordering, §3 after (6)](report.md#eq-6)

If the class map factors through a ray class group of modulus supported on $`\mathfrak c`$, the original axioms already imply (S). For $`b`$ and $`p\nmid\mathfrak c`$, choose a prime $`r`$ of class $`[b]`$ avoiding $`bp\mathfrak f(\chi_p)`$, using primes in ray classes. Reciprocity makes $`\chi_r`$ unramified at $`p`$. The quotient for $`b,r`$ has conductor $`br`$, so the conductor exponent of $`\chi_b`$ at $`p`$ is exactly $`\mathbf1_{p\mid b}`$. Every $`p\mid b`$ is tested by such a pair, so (O) is necessary and sufficient for (P) here. See Milne, *Class Field Theory*, v4.03, V Theorem 2.2, for primes in ray classes.

<a name="sec-2"></a>

## 2. A counterexample satisfying (O)

Work in $`\mathbf Q(i)`$ with $`P=(7)`$, $`Q=(23)`$, primary generators $`u=-7`$, $`v=-23`$, $`\ell=(3+2i)`$ and $`\mathfrak c=(16)\ell`$. Write $`K(w)`$ for the primitive quartic Kummer character of $`w`$, using arithmetic Frobenius, so $`K(w)(d)=(w/d)_4`$ for integral $`w`$ and ideals $`d`$ prime to $`2w`$. For ideals $`t`$ prime to $`PQ\mathfrak c`$, put $`\beta_t=K(\alpha_t)`$ using the multiplicative primary generator. Define

<a name="eq-h1"></a>

```math
 \tau_1=1,\qquad \tau_P=K(uv^3),\qquad
 \tau_Q=K(u^3v),\qquad \tau_{PQ}=K(uv).\qquad(\text{H1})
```

To give $`P,Q`$ the same colour, evaluate a character of exact order four of $`\mathbf F_{13}^{\times}`$ at $`\alpha_b\bmod\ell`$, calling the result $`\eta(b)`$. It factors through the ray classes modulo $`\mathfrak c`$, since a generator congruent to $`1\bmod\mathfrak c`$ is already primary. The ratio $`\eta(P)/\eta(Q)`$ has order four since $`u/v\equiv2\bmod\ell`$ is a nonsquare. Choose $`j(t)\bmod4`$ so that $`\rho_t=\mathop{\mathrm{prim}}(\beta_t\eta^{j(t)})`$ satisfies

<a name="eq-h2"></a>

```math
 \rho_t(P)/\rho_t(Q)=\tau_P(t)/\tau_Q(t).\qquad(\text{H2})
```

There is a unique solution, additive in $`t`$, since the evaluations are multiplicative in $`t`$. For squarefree $`b=et`$, $`e\mid PQ`$, put $`\chi_b=\mathop{\mathrm{prim}}(\tau_e\rho_t)`$. The character has trivial infinite type and order dividing four. Every prime of $`b`$ has tame inertia of order four because its Kummer valuation is odd and the correcting character is unramified there. See R. Sharifi, *Algebraic Number Theory*, Theorem 9.3.8, p. 197.

For the colour of any ideal strip off all $`P,Q`$ powers to obtain $`t`$. Record $`v_P(b)+v_Q(b)\bmod3`$, the dyadic fourth-power class of $`\alpha_t`$, $`\mathrm Nt\bmod8`$, $`j(t)`$, $`\eta(t)`$, all $`\tau_e(t)`$, and $`\rho_t(P),\rho_t(Q)`$. On squarefree indices the first coordinate takes the values $`0,1,2`$ for $`e=1`$, $`e\in\{P,Q\}`$ and $`e=PQ`$ respectively, giving $`P,Q`$ the same value. All coordinates are homomorphisms into finite groups. For indices avoiding $`PQ`$, quartic reciprocity gives the ratio for the $`\beta`$ factors from the norms modulo 8, and the $`\eta`$ factors are recorded. If just one index has exceptional part $`e\ne1`$, the extra ratio against the other index $`w`$ is $`\tau_e(w)/\rho_w(e)`$ or its inverse. Its values for $`e=P,Q`$ agree by construction. If both coprime indices meet $`PQ`$, both entries vanish. This proves (1.2). See Gao and Zhao, arXiv:2102.02373, §2.1, p. 2.

Coprime equal-colour indices either both avoid $`PQ`$, or have the form $`Pt,Qw`$ up to exchange. In both cases the auxiliary twists cancel and the dyadic fourth-power classes agree, so the quotient of the $`\rho`$ factors has conductor $`tw`$. In the second case $`\tau_P/\tau_Q`$ is the quadratic character of $`v/u`$. Its conductor is $`PQ`$ because its valuations there are odd and $`u,v`$ are both $`1\bmod8`$, hence squares in $`\mathbf Q_2\subset k_{(1+i)}`$. The two conductor factors are coprime. This proves original (3). Yet $`[P]=[Q]`$ and the primitive square of their quotient is trivial. In each column every ramified prime outside $`\mathfrak c`$ has quartic inertia. Squaring therefore preserves its starred zero pattern and hence reciprocity, although (P) fails.

**Primitive reciprocity is independent of (P).** The preceding example preserves primitive reciprocity and fails (P). For the converse, keep the same primes, set $`\rho_t=\beta_t`$, replace $`\tau_Q`$ by $`K(u^2v)`$, and record $`v_P(b),v_Q(b)`$ separately modulo two. Retain the coordinates of $`t`$ above, dropping $`j,\eta`$. The same reciprocity check applies, now with $`e`$ determined by the colour. Coprime equal-colour indices both avoid $`PQ`$, so their quotient has conductor $`tw`$ before and after squaring. (P) and (O) both hold. But $`\psi_P(Q)=0`$ and $`\psi_Q(P)\ne0`$, since the exponent of $`v`$ in $`uv^3`$ is odd and the exponent of $`u`$ in $`u^2v`$ is even. No sign or class map can give primitive reciprocity on this pair. Both primes have nonrecurrent colours, since the two recorded valuation parities distinguish each from every other prime. Raising (1.2) directly always gives reciprocity for the *pointwise* power.

<a name="sec-3"></a>

## 3. Corrected Corollary 1.2

For an order-$`n`$ GL family as in §1 satisfying **(R)**, every $`\varepsilon>0`$, $`M,N\ge1`$ and complex sequence $`(z_b)`$ satisfy

<a name="eq-h3"></a>

```math
 \sum_{\mathrm Na\le M}^{\ast}\left|\sum_{\mathrm Nb\le N}^{\ast}z_b\psi_b(a)\right|^2
 \le C_{k,\mathfrak c,\varepsilon}\,L\,(MN)^\varepsilon(M+N)
       \sum_{\mathrm Nb\le N}^{\ast}|z_b|^2,\qquad
 L=\#\{(C([b],u)^h)_{u\in U}: b\text{ starred}\}.\qquad(\text{H3})
```

Both stars select squarefree ideals prime to $`\mathfrak c`$. The factor $`L`$ counts the distinct powered sign rows restricted to the recurrent colours $`U`$. Thus $`L\le|\mathop{\mathrm{im}}[\cdot]|`$, bounded by the ray class number whenever the class map factors through that ray class group. Under (S) and (O), the corrected quadratic theorem applies directly to the primitive powers by §1. It also applies directly under (P) if the inherited (1.2) holds at all entries restored by primitive induction. [Quadratic sieve, §1, (1)](report.md#eq-1)

**Proof.** The implications are $`\mathrm{(P)}\Rightarrow\mathrm{(R)}\Rightarrow\text{the displayed sieve}`$, and $`\mathrm{(O)}\Rightarrow\mathrm{(R)}`$ by restriction. Fix a recurrent prime $`q`$. For any $`p\nmid\mathfrak c`$, choose $`q'\ne q,p`$ of the same colour as $`q`$ outside $`\mathfrak f(\chi_p)`$. Original reciprocity gives $`\chi_{q'}(p)\ne0`$, and original (3) gives $`\mathfrak f(\mathop{\mathrm{prim}}(\chi_q\overline{\chi_{q'}}))=qq'`$. Hence $`v_p(\mathfrak f(\chi_q))=\mathbf1_{p=q}`$. At $`p=q`$ the quotient inertia is $`I_{q,q}`$, proving the first implication.

For the second implication, fix the finite comparison set $`S_0`$ containing the primes dividing $`2\mathfrak c`$, and its quadratic comparison family $`\beta^{(2)}`$. Apply the three steps of the quadratic transfer, numbered (3)–(6) in [the sieve proof, §3](report.md#sec-3).

1. **Prime columns, (3).** For recurrent $`q\notin S_0`$, (R) and the preceding conductor calculation give $`\mathfrak f(\psi_q)=q`$ outside $`\mathfrak c`$. At $`q`$ there is only one nontrivial quadratic inertia character. Thus $`\psi_q=\theta_q\beta_q^{(2)}`$ with $`\theta_q`$ in the fixed finite group of quadratic characters unramified outside $`S_0`$.
2. **Reciprocity and partition, (4)–(5).** For starred $`b`$ and recurrent $`q\notin S_0`$ with $`q\nmid b`$, the conductor of $`\chi_q`$ gives $`\chi_q(b)\ne0`$. Original reciprocity makes $`\chi_b(q)\ne0`$ as well, so $`\psi_b(q)=C([b],[q])^h\psi_q(b)`$. Write $`t`$ for the part of $`b`$ outside $`S_0`$. In partition (4) the powered sign row and the three other data ($`b/t`$, the $`S_0`$-local squareclasses of the Kummer parameter of $`t`$, and the evaluations $`\theta\mapsto\theta(t)`$) are fixed. For any two columns in the part, reciprocity now gives equal values of $`\psi_b\beta_t^{(2)}`$ at all but finitely many primes, since only finitely many primes have nonrecurrent colour. This gives the common idèle character $`\delta`$ of (5), with $`\psi_b=\delta\beta_t^{(2)}`$ throughout the part.
3. **Primitive ideal values, (6).** Given (5), multiplicativity of the comparison parameters and the zero extension of primitive ideal values give the row formula (6), including at primes ramified in $`\delta`$. Summing the comparison bound there and applying Cauchy–Schwarz over the $`O_{k,\mathfrak c}(L)`$ parts proves the stated estimate. No further target reciprocity enters. [Row identity, §3, (6)](report.md#eq-6)

In fact only recurrent $`q\notin S_0`$ enter the comparison. In the second example of §2, $`\psi_P(Q)=0\ne\psi_Q(P)`$ at two nonrecurrent primes. The three steps above still give the sieve.

There is also a distinction between fixed and refined classes for (3) itself. Under (O), adjoin $`v_p(b)\bmod2`$ for the finitely many nonrecurrent primes outside $`\mathfrak c`$. Coprime equal refined classes avoid those primes. At each remaining $`p\mid b`$, the competing $`\chi_a`$ is unramified by reciprocity with $`\chi_p`$, whose conductor outside $`\mathfrak c`$ is $`p`$ by the preceding argument. Thus (P) holds for the refined classes. The asymmetric zeros in §2 explain why this need not yield a quadratic Definition 1 family.

<a name="sec-4"></a>

## 4. Residue symbols and the Lean interface

**BGL.** In Appendix II of arXiv:1112.1650v1, $`S`$ contains all primes over $`n`$, $`\mathop{\mathrm{supp}}\mathfrak c=S`$, and $`x\equiv1\bmod\mathfrak c`$ is a local $`n`$-th power throughout $`S`$. Fix the representative $`E`$ of the class of $`b`$ and its chosen $`m_E`$, with $`(m_E)\mathcal O_S=E\mathcal O_S`$. BGL write $`b=(x_b)E\mathfrak g^n`$, $`x_b\equiv1\bmod\mathfrak c`$, choosing $`\mathfrak g`$ coprime to the argument of the symbol. Thus $`t_b=x_bm_E`$ may vary with the argument. For two choices the ratio $`t_b/t'_b=x_b/x'_b`$ is a local $`n`$-th power at $`S`$ and has valuations divisible by $`n`$ elsewhere. Its Kummer character is therefore trivial at $`S`$ and unramified elsewhere by the tame formula. Since $`k`$ is totally imaginary, it induces an ideal class character that kills the classes of the primes in $`S`$. It therefore factors through $`\mathrm{Cl}(\mathcal O_S)=1`$. Hence every choice gives the same Artin character, BGL’s $`\chi_b`$. See BGL, Appendix II, construction of the residue symbol.

The local unit character is $`(t_b,\cdot)_{p,n}`$ and its $`h`$-th power is the character of $`\sqrt{t_b}`$. For $`p\notin S`$, put $`m=v_p(t_b)\equiv v_p(b)\pmod n`$ and $`q=\mathrm Np`$. The tame formula on a unit $`z`$ is $`\bar z^{-m(q-1)/n}`$ in Sharifi’s convention. Since $`\kappa(p)^\times`$ is cyclic and $`n\mid q-1`$, the image has order $`n/\gcd(n,m)`$. This gives order $`n`$ at every prime of squarefree $`b`$ and order one elsewhere outside $`S`$, proving (S) and (O). See Sharifi, *Algebraic Number Theory*, Definition 9.3.2, Proposition 9.3.4, Theorem 9.3.8 and Lemma 10.10.5.

At $`v\in S`$ the radicand has the local class of $`m_E`$. Thus equal classes have identical characters at $`S`$, and the full conductor is

<a name="eq-h4"></a>

```math
 \mathfrak f(\psi_b)=b\,\mathfrak d_E,\qquad \mathfrak d_E\mid\mathfrak c.\qquad(\text{H4})
```

Their coprime quotient has exact conductor $`ab`$. The global quadratic Hilbert product formula gives the sign $`\prod_{v\in S}(m_{E_a},m_{E_b})_{v,2}`$, since outside $`S`$ the two coprime supports contribute the two symbol values and $`k`$ is totally imaginary. With $`H_{\mathfrak c}`$ the ray class group, $`L\le|H_{\mathfrak c}/H_{\mathfrak c}^{\,n}|\le|H_{\mathfrak c}|`$. BGL’s pointwise powers agree with the primitive powers on every starred row. Their application requires no additional assumption. See Sharifi, Lemma 10.10.7 and Theorem 10.10.8, and BGL, Lemmas 2.1 and 2.3 and §3.2 after (3.10). [Application to the recursion, §4](cor12.md#sec-4)

**Lean statements.** For an abelian group of finite-order idèle characters, the hypotheses `RayRealisation`, `UnramifiedAgreement` and `ConductorByUnits` relate primitive ideal values and conductor exponents to the local characters. Under these hypotheses, `HalfPower.quotientTest_iff` proves the equivalence in (P), and `HalfPower.quotientTest_implies_recurrent` proves (R). With the comparison and summation inputs of the linear sieve, `HalfPower.correctedCorollary` proves (H3) for primitive powers. [Quotient conductors](../../Masullo/QRH/MeanSquare/HalfPowerLocal.lean) · [Recurrent-prime sieve](../../Masullo/QRH/MeanSquare/HalfPowerSieve.lean)

For BGL’s totally imaginary field, the formalisation assumes ray representatives, Kummer–Artin realisation, the tame unit formula and the Hilbert product formula. From them it derives the quadratic family and agreement of primitive and pointwise powers on starred rows. With the same analytic and comparison inputs, `Residue.residueSieve` applies to both matrices, with $`L`$ bounded by the ray class number. [Residue characters](../../Masullo/QRH/MeanSquare/ResidueHalfPower.lean) · [Arithmetic and analytic hypotheses](../../CREDITS.md#even-order-hecke-families)
