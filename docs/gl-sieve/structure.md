# From one quadratic residue sieve to all Goldmakher–Louvel families

Let $`k`$ be a number field, $`n`$ its absolute ideal norm and $`\mathfrak c`$ a nonzero integral ideal. Products and quotients of characters are taken as idèle class characters, or equivalently as the primitive characters inducing their products. Each primitive ideal character takes value zero at primes dividing its conductor. The two conventions give different answers at a prime where ramification cancels. Goldmakher and Louvel specify the product convention in §2 and use it in §6.1. Here GL denotes L. Goldmakher and B. Louvel, *A quadratic large sieve inequality over number fields*, arXiv:1112.1642v2. [GL, Definition 1 and §§2, 6.1](https://arxiv.org/pdf/1112.1642v2)

<a name="transfer"></a>

<a name="sec-1"></a>

## 1. A theorem of comparison

Choose a finite set $`S`$ of finite primes containing those above 2 and those dividing $`\mathfrak c`$, such that their classes generate the narrow ideal class group. This set may be chosen in terms of $`k,\mathfrak c`$ alone. For each prime $`p\notin S`$, fix $`x_p\in k^\times`$, totally positive at the real places, with valuation 1 at $`p`$ and valuation zero at all other finite primes outside $`S`$. Such a choice is possible since $`p`$ differs from an ideal supported on $`S`$ by a principal ideal with totally positive generator. For squarefree $`b`$ prime to $`S`$, put $`x_b=\prod_{p\mid b}x_p`$, and let $`\beta_b`$ be the quadratic Artin character of $`k(\sqrt{x_b})/k`$, allowing the trivial character. This construction works for every ideal class group.

Write $`\mathcal V_S=\prod_{p\in S}k_p^\times/k_p^{\times2}`$, a finite group, and $`\ell(b)=(x_b\bmod k_p^{\times2})_{p\in S}`$. The local components of $`\beta_b`$ are $`y\mapsto(x_b,y)_p`$ for the quadratic Hilbert symbol. In odd residue characteristic a unit gives an unramified or split quadratic extension, and an element of odd valuation gives a tamely ramified quadratic extension of conductor exponent 1. Thus $`\beta_b`$ has trivial infinite type and its conductor outside $`S`$ is exactly $`b`$. For coprime $`b,c`$ outside $`S`$, Hilbert reciprocity gives $`\beta_b(c)\beta_c(b)=C_0(\ell(b),\ell(c))`$, where $`C_0`$ is the product of the Hilbert symbols over $`S`$. Indeed, outside $`S`$ the symbol is 1 at a prime dividing neither index, and at $`p\mid c`$ it equals $`\beta_b(p)`$. The real factors are 1. If $`\ell(b)=\ell(c)`$, the two local Kummer characters coincide everywhere on $`S`$. For coprime $`b,c`$ their primitive product then has conductor exactly $`bc`$. Hence $`\beta`$ is a GL family for the modulus supported on $`S`$. Under multiplication of coprime indices the characters multiply as idèle class characters because $`x_{bc}=x_bx_c`$. The local Artin interpretation and the global product law are the class field theory inputs. [Milne, *Class Field Theory*, III, Theorem 4.4 and Remarks 4.5, 4.8](https://www.jmilne.org/math/CourseNotes/CFT.pdf)

A *canonical sieve estimate* means that for all $`X,Y\ge1`$ the matrix $`(\beta_b(a))`$ on squarefree $`a,b`$ outside $`S`$, of norms at most $`X,Y`$, has squared operator norm at most $`B_\epsilon (XY)^\epsilon(X+Y)`$. The following reduction uses this estimate only for this one choice of characters.

**Transfer theorem.** Let the primitive quadratic characters $`(\chi_b)`$ satisfy the two recurrent-prime conditions of [§1](report.md#sec-1). Let $`U_\infty`$ be the set of classes containing infinitely many prime ideals prime to $`\mathfrak c`$, and let $`L`$ be the number of distinct vectors $`(C([b],u))_{u\in U_\infty}`$ for starred indices $`b`$. This count refers to the chosen finite colouring. Once the family and the map $`[\cdot]`$ are fixed, each recurrent entry is forced by $`C([b],u)=\chi_b(q)/\chi_q(b)`$ at a prime $`q`$ of colour $`u`$ outside $`b`$ and the conductor of $`\chi_b`$. Such primes exist by recurrence and the denominator is nonzero by reciprocity. In particular $`L\le |G|`$. Given the canonical sieve estimate, the GL large sieve on squarefree ideals prime to $`\mathfrak c`$ holds with constant at most

```math
B_\epsilon\,2^{2s_0}|\mathcal V_S|\,|T|\,\zeta_k(1+2\epsilon)\,L,\qquad s_0=\#\{p\in S:p\nmid\mathfrak c\},
```

where $`T`$ is the group of characters of order dividing two with arbitrary real signs, unramified at every finite prime outside $`S`$. Condition 2 of §1 gives the exact product conductor for distinct prime indices of the same colour in $`U_\infty`$. Reciprocity is used only between a starred index and a coprime prime index of recurrent colour, including equality at zero entries. No product law for the target colouring enters the transfer. The fixed-gcd proof for $`\beta`$ uses $`\ell(gb)=\ell(g)\ell(b)`$ to identify the reduced class. The estimate is independent of the number and size of the exceptional primes and of the conductors of individual members of the input family.

The group $`T`$ is finite. For $`v\in S`$, the subgroup $`1+\mathfrak p_v^{2v(2)+1}`$ consists of squares by Hensel's lemma applied to $`X^2-u`$ at 1. Every character in $`T`$ therefore factors through the narrow ray class group of modulus $`\prod_{v\in S}\mathfrak p_v^{2v(2)+1}`$, which is finite. The local square-class groups in $`\mathcal V_S`$ are finite by the same argument and reduction of valuations modulo two.

**Proof, first step.** For a prime $`q\nmid\mathfrak c`$ of class in $`U_\infty`$, the conductor of $`\chi_q`$ outside $`\mathfrak c`$ is $`q`$. To prove this at any $`p\nmid\mathfrak c`$, even $`p=q`$, choose a prime $`q'`$ of that class different from $`q,p`$ and outside the finite conductor of $`\chi_p`$. By reciprocity, $`0\ne\chi_p(q')=C([p],[q'])\chi_{q'}(p)`$. Thus $`\chi_{q'}`$ is unramified at $`p`$. The conductor of the primitive product $`\chi_q\chi_{q'}`$ is $`qq'`$, and an unramified local twist preserves the conductor exponent. This gives the assertion at $`p`$. The remaining classes contain only finitely many primes in total, since the group of classes is finite. The argument uses no prime-distribution result about those classes.

Call $`q`$ regular if $`q\notin S`$ and $`[q]\in U_\infty`$. For each regular $`q`$, the primitive character $`\theta_q=\chi_q\beta_q`$ belongs to $`T`$. Outside $`S\cup\{q\}`$ both factors are unramified. At $`q`$ both restrict to the unique nontrivial quadratic character of the local unit group, so their product is trivial on local units. This uniqueness follows because the residue characteristic is odd, principal units are squares, and the finite residue field has cyclic multiplicative group.

**Second step.** Write each starred $`b=b_0b'`$, with $`b_0`$ supported on $`S`$, $`b'`$ prime to $`S`$. Set $`\Delta_b=\chi_b\beta_{b'}`$ as a primitive product. For every regular $`q\nmid b`$,

<a name="eq-a"></a>

```math
\Delta_b(q)=C([b],[q])\,C_0(\ell(b'),\ell(q))\,\chi_q(b_0)\,\theta_q(b').\qquad(\text{A})
```

Indeed $`\chi_q`$ has conductor outside $`\mathfrak c`$ exactly $`q`$, hence is unramified at every divisor of $`b`$. Reciprocity implies $`\chi_b(q)\ne0`$ as well. Evaluation at $`q`$ thus agrees with pointwise multiplication. Apply reciprocity for $`\chi`$ and $`\beta`$ and use $`\beta_q(b')^2=1`$.

Partition columns by $`b_0`$, the sign row $`(C([b],u))_{u\in U_\infty}`$, $`\ell(b')`$, and the evaluation functional $`\theta\mapsto\theta(b')`$ on $`T`$. There are at most $`J_{\rm part}=2^{s_0}L|\mathcal V_S|\,|T|`$ parts, since $`b'`$ is prime to $`S`$ and the finite elementary abelian group $`T`$ has exactly $`|T|`$ sign characters. Equation (A) shows that $`\Delta_b`$ is a single character $`\delta`$ on each part. For two columns in one part their quotient is 1 on all but finitely many primes. Choose a common modulus containing the conductors and those excluded primes. Multiplicativity shows that the quotient is 1 on every integral ideal prime to that modulus, and hence is the trivial primitive character. In particular the finite set of nonregular primes contributes no factor to $`J_{\rm part}`$.

**Third step.** Fix a part. Let $`\mathfrak d_\delta`$ be the product of the primes outside $`S`$ ramifying in the corresponding $`\delta`$. Split each starred row as $`a=a_0ra_1`$, where $`a_0`$ is supported on $`S`$, $`r=(a/a_0,\mathfrak d_\delta)`$ and $`a_1`$ is prime to $`\mathfrak d_\delta`$ and every member of $`S`$. Since $`a`$ is squarefree, $`a_1`$ is prime to $`r`$ also. If a prime $`p\mid r`$ fails to divide $`b'`$, then $`\delta`$ ramifies at $`p`$ and $`\beta_{b'}`$ is unramified there. Hence $`\chi_b=\delta\beta_{b'}`$ ramifies there and the matrix entry is zero. In the remaining columns write $`b'=rb_1`$. There is an exact identity

<a name="eq-b"></a>

```math
\chi_b(a)=\chi_b(a_0r)\,\delta(a_1)\,\beta_r(a_1)\,\beta_{b_1}(a_1).\qquad(\text{B})
```

Here the first factor has modulus at most one and depends only on the column for fixed $`a_0,r`$. The next two factors are unit-modulus row weights. To check (B) on $`a_1`$, both $`\delta`$ and $`\beta_r`$ are unramified there. At a common prime of $`a_1`$ and $`b_1`$ the two sides vanish, and at the other primes multiplicativity of the idèle characters proves the identity. This deals with shared primes of $`\mathfrak d_\delta`$ and $`b'`$ where passage to a primitive character changes the value.

For each $`a_0,r`$ enlarge the remaining rows to all canonical rows of norm at most $`M/n(r)`$. The column $`b_1`$ has norm at most $`N/n(r)`$. Apply the canonical sieve to the coefficients $`z_{b_0rb_1}\chi_{b_0rb_1}(a_0r)`$, extended by zero outside the selected columns. If $`n(r)`$ exceeds either cut-off the contribution is zero. In every other case the resulting bound is

```math
B_\epsilon(MN)^\epsilon(M+N)n(r)^{-1-2\epsilon}\sum_{\substack{b\text{ in the part}\\r\mid b'}} |z_b|^2.
```

For this part the rows are disjoint as $`a_0,r`$ vary. The sum over $`a_0`$ costs at most $`2^{s_0}`$, and after fixing $`b`$ the sum over $`r\mid (b',\mathfrak d_\delta)`$ is at most $`\zeta_k(1+2\epsilon)`$. Finally Cauchy–Schwarz in the original column sum costs at most $`J_{\rm part}`$, and the squared coefficient masses of the parts sum to $`\sum_b|z_b|^2`$. This proves the transfer theorem.

Taking the canonical family itself as input shows that a theorem for all GL families over all moduli includes the canonical estimate. For $`k=\mathbb Q`$, take $`x_p=p`$. Heath-Brown's Theorem 1 proves the canonical estimate by restricting the two sums to the desired subfamily, so the transfer gives the result unconditionally for every GL family over $`\mathbb Q`$ and every modulus. [Heath-Brown, *A mean value estimate for real character sums*, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf)

<a name="consequences"></a>

<a name="sec-2"></a>

## 2. What the abstract axioms imply

Write $`F`$ for the fixed GL family. By (A) its conductors satisfy $`n(\mathfrak f_b)\asymp_{k,\mathfrak c,F}n(b)`$. At each prime outside $`S`$, the conductor of $`\chi_b`$ is supported on the symmetric difference of the prime divisors of $`b'`$ and $`\mathfrak d_\delta`$, by uniqueness of the tame quadratic unit character. The local conductor exponents on $`S`$ are uniformly bounded by $`2v(2)+1`$ as above. Only finitely many $`\mathfrak d_\delta`$ occur. Thus the conductor agrees with the index away from a finite family-dependent set. Each primitive character occurs at most $`J_{\rm part}`$ times. Within one part its product with $`\delta`$ recovers $`\beta_{b'}`$, whose conductor outside $`S`$ recovers $`b'`$. In particular the bound allows repeated columns.

**Conductor ratio can be unbounded with bounded $`|G|`$.** Take $`k=\mathbb Q,\mathfrak c=(4)`$, and let $`\sigma`$ exchange the primes $`p=5`$ and $`q\equiv1\bmod4,\ q\ne p`$, fixing all other primes. Extend $`\sigma`$ multiplicatively. Let $`\chi_b`$ be the primitive even quadratic character associated to the odd squarefree positive integer $`\sigma(b)`$, given by fundamental discriminant $`\sigma(b)`$ or $`4\sigma(b)`$ according to its residue modulo 4. For every positive odd integer $`a=p^iq^jt`$ with $`(t,pq)=1`$, take the class $`(i\bmod2,j\bmod2,t\bmod4,(t/p),(t/q))`$, a homomorphism to a group of order 32. For a starred coprime pair $`a=p^iq^jt`$ and $`b=p^{i'}q^{j'}s`$, if $`ij'+ji'>0`$ both entries vanish. Otherwise their product is

```math
(-1)^{(t-1)(s-1)/4}
 \big((t/p)(t/q)\big)^{i'+j'}
 \big((s/p)(s/q)\big)^{i+j}.
```

This follows by expanding the Jacobi symbols and using $`p,q\equiv1\bmod4`$. The expression defines $`C`$ on pairs of classes, including those on which both entries vanish. If the classes coincide, coprimality forces $`i=j=i'=j'=0`$, and $`a\equiv b\bmod4`$ gives conductor $`ab`$ for the primitive product. All axioms hold, and the family is injective. But $`\mathfrak f_{(5)}=(q)`$ and $`\mathfrak f_{(q)}=(5)`$, so their ratios to the original index can be arbitrarily large or small with the same group bound.

**Index multiplicativity can fail on good rows.** Take $`\mathfrak c=(8)`$ over $`\mathbb Q`$, $`\eta=(8/\cdot)`$, $`e(t)=\mathbf1_{t\equiv3\bmod8}`$ and $`\chi_b`$ the primitive character inducing $`\beta_b\eta^{e(b)}`$, where $`\beta_b`$ is the usual Kronecker character attached to positive odd squarefree $`b`$. On odd rows its value agrees with the pointwise product, including zeros. Use the classes $`b\bmod8`$. The additional reciprocity sign is $`\eta(a)^{e(b)}\eta(b)^{e(a)}`$, a function of the two classes, and the extra twists cancel for equal-class pairs. Thus the three axioms hold. The family is injective, its conductor outside 2 is exactly $`b`$, and $`\chi_1=1`$, while $`\chi_{35}(3)=1`$ and $`\chi_5(3)\chi_7(3)=-1`$.

**Necessary uniformity restriction.** In the rational threshold-deletion example let $`K`$ count the odd squarefree integers up to $`X`$. The $`K\times K`$ matrix at $`M=N=X`$ consists of ones and has repeated primitive columns. Testing it on the all-ones vector gives $`K^3\le (C_{k,\mathfrak c,\varepsilon}L)X^{2\varepsilon}(2X)K`$. Since $`K\asymp X`$ and $`L=2K`$, the total factor $`C_{k,\mathfrak c,\varepsilon}L`$ is $`\gg X^{1-2\varepsilon}\asymp_\varepsilon L^{1-2\varepsilon}`$ for $`0<\varepsilon<1/2`$. [Sign rows of the threshold example, §6, (L7)](linear.md#eq-l7)

The two kinds of prime-index hypothesis do have separate force. If the equal-class conductor condition is omitted, the all-trivial system has reciprocity group of order one and an all-ones matrix at every cut-off. To omit reciprocity instead, fix $`k=\mathbb Q`$, $`\mathfrak c=(4)`$ and $`p=3`$. Take $`[a]=(v_p(a)\bmod2,a\bmod4)`$ on all odd integers. On squarefree indices put $`\chi_b=1`$ for $`p\mid b`$ and $`\chi_b=\beta_b`$ otherwise. Coprime indices of equal class both avoid $`p`$, since they cannot both contain it. Their primitive product has conductor $`ab`$ by equality modulo 4. Yet the columns divisible by $`p`$ have positive density among the odd squarefree integers and are all trivial. Their indicator coefficients disprove the sieve even for this fixed system. These examples justify keeping both sorts of information, without asserting that every individual instance of either axiom is necessary. [Rank-one example in Lean](../../Masullo/QRH/MeanSquare/RationalRankOne.lean)

The script [check_structure.py](check_structure.py) tests the primitive twist decomposition (B), the reciprocity law of the prime permutation, and the failed index multiplicativity on rational ideals using exact integers.
