# The cost of the reciprocity sign rows

GL denotes L. Goldmakher and B. Louvel, *A quadratic large sieve inequality over number fields*, arXiv:1112.1642v2.

<a name="sec-1"></a>

## 1. The uniform estimate

For a number field $`k`$ and nonzero integral modulus $`\mathfrak c`$, fix the comparison places $`S`$, prime parameters $`x`$, local Hilbert pairings $`B`$, uniformisers $`\pi`$ and summation kernels $`H,J`$. For every $`\varepsilon>0`$ there is a constant $`C_{k,\mathfrak c,\varepsilon}`$, allowed to depend on these fixed choices, such that every quadratic family of GL Definition 1 at that modulus satisfies

<a name="eq-l1"></a>

```math
 \sum_{n(a)\le M}^{\ast}\Big|\sum_{n(b)\le N}^{\ast}z_b\chi_b(a)\Big|^2
 \le C_{k,\mathfrak c,\varepsilon}\,L\,(MN)^\varepsilon(M+N)
       \sum_{n(b)\le N}^{\ast}|z_b|^2 .\qquad(\text{L1})
```

Here $`n`$ is absolute ideal norm, $`M,N\ge1`$, and each star includes the unit and restricts to squarefree ideals prime to $`\mathfrak c`$. Write $`\sigma`$ for the family’s reciprocity sign. If $`U`$ consists of the colours attained by infinitely many primes outside $`\mathfrak c`$, then

<a name="eq-l2"></a>

```math
 L=\big|\{(\sigma([b],u))_{u\in U}:\ b\text{ starred}\}\big|
 \le |\mathop{\mathrm{im}}[\cdot]|.\qquad(\text{L2})
```

GL §2 takes the primitive character inducing the product in Definition 1(3). For the proof below it suffices to assume reciprocity for a starred index against a coprime prime of recurrent colour, including zeros, and exact product conductor for distinct primes of the same recurrent colour. [Quadratic sieve, §1, (1)](report.md#sec-1)

<a name="sec-2"></a>

## 2. One comparison family

Fix a finite set $`S`$ of finite primes containing the primes over $`2\mathfrak c`$ and the prime divisors of integral representatives for generators of the narrow class group. Write $`s=\prod_{p\in S}p`$, and call ideals prime to $`s`$ good. For every prime $`q\notin S`$, choose a totally positive $`x_q`$ with divisor $`q`$ outside $`S`$. Products of the primes of $`S`$ represent every narrow ideal class, so such an element exists. Make all these choices *before* specifying a target family. For good $`t`$, multiply the corresponding $`x_q`$ with their multiplicities to form $`x_t`$. Let $`\beta_t`$ be the primitive quadratic Kummer character of $`x_t`$, allowing the trivial character. For good squarefree $`t`$ its conductor outside $`S`$ is exactly $`t`$. Its reciprocity sign with another good index depends only on the two vectors of local square classes $`\ell(t)`$ in $`V_S=\prod_{v\in S} k_v^\times/k_v^{\times2}`$. Write $`\sigma_0`$ for the comparison sign. The fixed-gcd estimate and iteration give one constant $`C_\beta(\varepsilon)`$, as does the Kummer sieve theorem in the library under its named inputs. A bound depending on every auxiliary choice suffices, since the single choice serves all target families. See J. S. Milne, *Class Field Theory*, v4.03, III §4 and V §5. [Comparison sieve, §5, (15)–(16)](report.md#eq-15)

Let $`T`$ be the group of quadratic idèle class characters unramified at every finite prime outside $`S`$, including the identity. At $`v\in S`$ every unit congruent to 1 modulo $`v^{2v(2)+1}`$ is a square, by Hensel's lemma at 1. Consequently $`T`$ is contained in the character group of one finite narrow ray class group, with these local powers and all real places in its modulus. Both $`T`$ and $`V_S`$ are finite. At an odd prime the principal units are squares and the residue-field unit group is cyclic, so there is just one nontrivial quadratic restriction to local units. Hence if two primitive quadratic characters have the same ramified primes outside $`S`$, their product belongs to $`T`$. See Milne, I §§1.7–1.9, V Theorem 1.7 and Propositions 4.6–4.7.

<a name="sec-3"></a>

## 3. Recurrent prime columns

Fix $`q\notin S`$ of recurrent colour. For *each* prime $`p\nmid\mathfrak c`$, choose $`q'\notin S`$ of the colour of $`q`$ away from $`p,q`$ and the conductor of $`\chi_p`$. Then $`\chi_p(q')\ne0`$, so $`\chi_{q'}(p)\ne0`$ by reciprocity. Twisting by $`\chi_{q'}`$ preserves the conductor exponent at $`p`$ because $`\chi_{q'}`$ is trivial on local units there. The primitive product with $`\chi_q`$ has conductor $`qq'`$, which proves

<a name="eq-l3"></a>

```math
 v_p(\mathfrak f(\chi_q))=\mathbf1_{p=q}\qquad(p\nmid\mathfrak c).\qquad(\text{L3})
```

This includes $`p=q`$. In particular $`\chi_q=\theta_q\beta_q`$ as idèle characters for some $`\theta_q\in T`$. These identities hold for a cofinite set of test primes $`q`$. Each nonrecurrent colour occurs at finitely many such primes, and there are finitely many colours. The exceptional union can vary with the target family. Its size and the norms of its members never enter an estimate. See Milne, I §1.9, for the conductor on local units.

<a name="sec-4"></a>

## 4. Counting the parts

Write $`b=b_0t`$ with $`b_0\mid s`$ and $`t`$ good. Put $`d=\#\{p\in S:p\nmid\mathfrak c\}`$. Partition the columns using four data.

| Datum | Maximum number of values |
| --- | ---: |
| $`b_0`$ | $`2^d`$ |
| $`u\mapsto \sigma([b],u)`$ on $`U`$ | $`L`$ |
| $`\ell(t)`$ | $`\lvert V_S\rvert`$ |
| $`\theta\mapsto\theta(t)`$ on $`T`$ | $`\lvert T\rvert`$ |

Good $`t`$ allows evaluation as a sign for every $`\theta\in T`$, and evaluation is a homomorphism in $`\theta`$. The elementary abelian 2-group $`T`$ has $`|T|`$ such homomorphisms. Lean counts all $`2^{|T|}`$ sign vectors on its fixed list $`T`$. This larger factor still depends only on the fixed comparison data.

For fixed $`b`$, reciprocity in the two families gives, at all but finitely many primes $`q`$,

<a name="eq-l4"></a>

```math
 (\chi_b\beta_t)(q)
 = \sigma([b],[q])\,\chi_q(b_0)\,\theta_q(t)\,\sigma_0(\ell(t),\ell(q)).\qquad(\text{L4})
```

Indeed $`\chi_q(b)=\chi_q(b_0)\chi_q(t)`$, $`\chi_q(t)=\theta_q(t)\beta_q(t)`$ away from $`q\mid t`$, and $`\beta_q(t)\beta_t(q)=\sigma_0(\ell(t),\ell(q))`$. All four factors are identical across any one part. Thus $`\delta=\chi_b\beta_t`$, taken as a primitive character, is common to the part. For any *two* indices the equality holds on the complement of a finite set. Include those primes and the two conductors in a common modulus. Agreement on primes away from it implies agreement on all integral ideals away from it by factorisation, and these represent all its ray classes. This argument uses no bound on the modulus or on the discarded primes. Likewise the prime function $`\chi_b(q)/\chi_q(b)`$ is defined away from finitely many $`q`$, and two such functions agree there precisely when the two rows agree on $`U`$. This identifies $`L`$ intrinsically with a number of prime functions modulo finite discrepancies. See Milne, V Proposition 1.6.

<a name="sec-5"></a>

## 5. Rows and the conductor of a part

Fix one part, and let $`D`$ be the radical of the conductor of $`\delta`$ away from $`S`$. Write $`a=a_0rh`$, where $`a_0\mid s`$, $`r=(a/a_0,D)`$ and $`h`$ is good and prime to $`D`$. If $`p\mid r`$ and $`p\nmid t`$, then $`\delta`$ ramifies at $`p`$ and $`\beta_t`$ is unramified there, so $`\chi_b(a)=0`$. Thus only $`t=rv`$ contribute. On these entries,

<a name="eq-l5"></a>

```math
 \chi_b(a)=\chi_b(a_0r)\,\delta(h)\,\beta_r(h)\,\beta_v(h).\qquad(\text{L5})
```

At a prime of $`h`$ dividing $`v`$, both sides vanish. The actual ideal value $`\chi_b(a_0r)`$ permits cancellation of ramification at a common prime of $`\delta`$ and $`\beta_t`$. As $`a_0,r`$ are fixed in the row sum, absorb this factor into the coefficients without increasing their squared norm. The other two common factors have absolute value one. The indices $`v`$ label distinct columns because $`b_0,r`$ are fixed.

Apply the comparison estimate with both cut-offs divided by $`n(r)`$. Whenever both index sets are nonempty the reduced cut-offs are at least 1. The resulting factor is $`C_\beta(\varepsilon)(MN)^\varepsilon(M+N)n(r)^{-1-2\varepsilon}`$. For each column $`b`$, its coefficient reappears only at divisors $`r\mid t`$. Their weights sum to at most $`\zeta_k(1+2\varepsilon)`$ by the absolutely convergent positive ideal series. There are at most $`2^d`$ row factors $`a_0`$. Cauchy–Schwarz over the column parts costs their number exactly once in the squared norm, since their coefficient energies add. One may therefore take

<a name="eq-l6"></a>

```math
 C_{k,\mathfrak c,\varepsilon}
 =2^{2d}|V_S|\,|T|\,\zeta_k(1+2\varepsilon)\,C_\beta(\varepsilon).\qquad(\text{L6})
```

The formula is independent of both the number and the norms of primes of $`D`$.

A variant uses the ideal divisor bound. In the preceding row decomposition apply the comparison sieve at $`\varepsilon/2`$ and the original cut-offs $`M,N`$. Each coefficient is counted at most $`\tau(t)\ll_{k,\varepsilon} N^{\varepsilon/2}`$ times. Since $`M\ge1`$, this gives the asserted exponent.

<a name="sec-6"></a>

## 6. Rank-one examples over the rationals

Over $`\mathbb Q`$ at $`(4)`$, let $`P`$ contain all the odd primes up to $`X`$ and no others. Write an odd squarefree $`b=ut`$ with $`u`$ supported on $`P`$ and $`t`$ prime to $`P`$. Erase $`u`$ when $`u\le X`$. The radicand $`d_b`$ of the primitive Kronecker character is $`t`$ in that case and $`b`$ otherwise. A multiplicative colouring records the parities of the valuations at $`P`$, the $`P`$-free part modulo 4, and its Legendre symbols at $`P`$. For coprime indices, quadratic reciprocity expresses the ratio of values through these data, since the primes of each radicand divide its index. Coprime equal-colour indices both avoid $`P`$ and are equal modulo 4, so the primitive product has conductor exactly their product. This verifies Definition 1. For positive odd squarefree $`d`$ the associated fundamental discriminant is $`d`$ or $`4d`$ according to $`d\bmod4`$. See H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I*, §9.3, Theorem 9.13 (doi:10.1017/CBO9780511618314).

Set $`e=b/d_b`$, and $`K(X)=\#\{1\le m\le X:m\text{ odd squarefree}\}`$. On primes $`q>X`$ away from $`b`$, the row is

<a name="eq-l7"></a>

```math
 \frac{\chi_b(q)}{\chi_q(b)}
 =(-1)^{((d_b-1)/2)((q-1)/2)}(q/e).\qquad(\text{L7})
```

There are $`K(X)`$ possible $`e`$. Each occurs with either parity of $`(d_b-1)/2`$, by taking the rough part to be 1 or a prime congruent to 3 modulo 4 above $`X`$. The Chinese remainder theorem makes the mod-4 and Legendre signs independent, and Dirichlet's theorem gives infinitely many test primes for each pattern. Hence $`L=2K(X)`$. The all-ones matrix through $`M=N=X`$ has squared norm $`K(X)^2`$. Since $`K(X)\asymp X`$ (the elementary odd squarefree lower bound in the library suffices), any allowed constant after removing $`(MN)^\varepsilon(M+N)`$ is $`\gg_\varepsilon L^{1-2\varepsilon}`$ for $`0<\varepsilon<1/2`$. This uses the threshold on the erased part. Unconditional erasure of all small-prime factors gives the same low matrix and $`L=2^{|P|+1}`$. See Milne, V Theorem 2.2, for primes in ray classes.

At $`X=15`$, direct enumeration gives **14** distinct rows for threshold erasure and **64** for unconditional erasure. Both low matrices are the same $`7\times7`$ all-ones matrix. For the check take $`P=(3,5,7,11,13)`$ and all $`b=ut`$ with $`u\mid15015`$ and $`t=1,19`$. In increasing order through primes $`q>19`$, take the first for each vector $`(q\bmod4,(q/p)_{p\in P})`$. All 64 vectors occur by $`q=1621`$. For each erasure rule, form the vector of directly evaluated products $`(d_b/q)\prod_{p\mid b}(q/p)`$ for each $`b`$, and count the distinct vectors. Euler's criterion calculates every factor.

<a name="sec-7"></a>

## 7. Lean statements

`General.numberFieldFamilySieve_narrow` puts the constant before the target characters, their conductors, the finite colouring and the sign function. It assumes [the two recurrent-prime conditions of §1](report.md#sec-1) and trivial infinite type for the target columns. `General.numberFieldFamilySieve_linear` follows by restricting a Definition 1 witness to those tests. `Comparison.signRow` is the germ of the product of the two transposed prime entries. For each starred index this product equals its reciprocity sign at all but finitely many primes. Hence `Comparison.NarrowFamily.signRowCount_eq` identifies the germ count with (L2) for the given colouring. `Comparison.NarrowFamily.signRowCount_le_classImage` bounds this count by the number of colours attained on starred indices.

The partition theorem `Comparison.card_twistKeys_recurrent` also applies to a fixed comparison family other than Kummer. It uses the comparison's own sign row at the reduced index, so the number of comparison labels is fixed before the target is given. For Kummer each such row is determined by the local profile. The finite list in `Comparison.FiniteQuadraticTwists` provides the evaluations at good ideals. Counting every sign vector on this list avoids formalising the order of its character group. The proof of recurrent prime support in Lean establishes the vanishing equivalence needed by this input. The local argument above also gives the exact exponent.

`Comparison.bound_twist_block` retains the full cut-offs and counts the divisors of each column. It constructs a primitive representative of the quotient by minimising its ray modulus. It uses `UnramifiedTwistEvaluation` to determine ideal values including zeros. Thus the displayed constant using the zeta value belongs to the first mathematical proof. The Lean theorem uses the divisor-bound variant and asserts the existence of a uniform constant.

[Uniform sieve](../../Masullo/QRH/MeanSquare/General/Sieve.lean) · [Sign rows](../../Masullo/QRH/MeanSquare/FamilySignRows.lean) · [Partition](../../Masullo/QRH/MeanSquare/FamilyPartition.lean) · [Twisted blocks](../../Masullo/QRH/MeanSquare/FamilyTwistSieve.lean)
