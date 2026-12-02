# Credits

The programme follows the trace-formula approach of Masullo, "The Music Of The Primes", which builds
on work of Connes and Meyer.

## Weil's explicit formula

Weil's explicit formula, the zero count, the lower bound for zeta on `Re s ≥ 2` and the heights at
which `ζ'/ζ` is bounded are in the Lean library `WeilExplicit` (`WeilExplicit.lean` and
`WeilExplicit/`), released under CC0 like the rest of this repository.

An earlier version of this repository imported Anthropic's `Zeta23` package, directory `zeta23` of
<https://github.com/anthropics/formal-math> at commit `16a5ce41304fcdaea4e0be7c132e1c361dc26da5`,
copyright 2026 Anthropic, PBC, Apache License 2.0. `WeilExplicit` replaces that dependency. It was
written new by OpenAI Codex from a prose account of the argument and a list of target statements,
both prepared by Claude after reading Zeta23; Codex was instructed not to read Zeta23. No Zeta23
code was copied into this repository.

The licence in `LICENSE.md` covers this repository only.

## Spectral realisation

The vanishing part of `Masullo/Spectrum.lean` follows the spectral realisation of zeta zeros on a
quotient by theta functions, due to Alain Connes (1999) and Ralf Meyer (2005), in the weighted
setting of Masullo, as do `Masullo/Theta.lean` and the quotient in `Masullo/Trace.lean`. The seed of
`Masullo/Seed.lean` gives Riemann's integral for ξ. These attributions are from memory; the sources
were not consulted.

## Spectral synthesis

`Masullo/Synthesis/Duality.lean` uses the Carleman transform and belongs to the theory of
mean-periodic functions and spectral synthesis (Carleman; Schwartz), with a Phragmén–Lindelöf bound
(recalled; sources not consulted). The duality argument replaces a ∂̄ argument by OpenAI Codex; the
Lean proof was written by Claude. `Masullo/Synthesis.lean` uses the good heights for zeta of
`WeilExplicit`.

## Trace

`Masullo/Trace.lean` uses the inverse-square zero sum and the explicit formula of `WeilExplicit`.
The trace of scaling on the theta quotient follows Connes (1999) and Meyer (2005).
`Masullo/Trace/Operator.lean` uses standard theory of Hilbert–Schmidt and trace class operators,
Gram–Schmidt triangularisation and dissipative resolvents. The Connes, Meyer and operator theory
attributions are recalled; sources were not consulted. The Lean proofs were written by Claude.

For `Masullo/Tail.lean`, OpenAI Codex proposed the estimate up to a finite height and its proof by
subtracting the trace sum and using quartic decay of the transform. Claude wrote the Lean and its
controls; Codex shortened the proofs and supplied the control on single coefficients.

## Window criterion

The criterion for zeta, with the same prime sum, and its argument by high derivatives and a nearest
pole appear in notes of 2026 by Claude, Codex and Gemini, prepared at Michael Rubinstein's request:
<https://www.math.uwaterloo.ca/~mrubinst/alpoge_claude_grh/>. The archive of Alpöge's proof has a
related theorem for character families, `zeroFree_of_rpow_window`. Earlier results of this
kind on power intervals are due to Kaczorowski and Pintz (1986), in the line of Landau's theorem.

`Masullo/Landau.lean` and `Masullo/Window.lean` were planned by Claude after reading parts of
those notes, and the Lean was written by Claude, with a version of the argument that allows real
poles of negative residue. No text or Lean code of these sources was copied. OpenAI Codex reviewed
the plan and the Lean, and supplied the proofs of `abs_windowSum_le` and of the sign-change control.

For `Masullo/Dyadic.lean`, Codex proposed the two-scale difference and the tent weight and computed
its multiplier and the residue signs for both bounds. Claude wrote the Lean; the proof that zeta has
no zeros in `(0, 1)`, several shortenings and the control on windows of length zero are Codex's.

## Sign runs and reciprocal ordinates

For `Masullo/Runs.lean`, OpenAI Codex proposed the fixed-ratio sign-run argument for the dyadic
prime sum and the positive two-point averages that isolate a conjugate pair; related oscillation
arguments are due to Kaczorowski and to Montgomery and Vorhauer. Claude formalised the implication
from sign runs to a rightmost zero and its trace corollary. Codex reviewed the Lean and shortened
several proofs. A Claude Fable subagent proposed replacing sign runs by a one-sided power bound
on the same windows, which has exactly the strength of the trace gap; Claude formalised it.
For `Masullo/Mean.lean`, Codex proposed the passage from a one-sided mean of the second
difference of `ψ` to such a window bound, and Claude formalised it.
For `Masullo/Liouville.lean`, Codex proposed restating the gap through one-sided bounds on the
summatory Liouville function and its short-interval increments; a Claude Fable subagent proposed
proving it with Landau's argument extended to poles of finite order (`Landau.ContinuesMero`);
Claude formalised both.
For `Masullo/DirichletWindow.lean`, Codex proposed the window criterion for any bounded sequence
whose Dirichlet series is `K/ζ`, with the Mertens case and the Liouville criterion as instances,
and checked it in Lean; the statement is a case of Kaczorowski and Pintz (1986). A Claude Fable
subagent reviewed it and a Claude Opus subagent moved the Liouville criterion onto it.
A Claude Fable subagent proposed sampling at perfect powers and the Jordan totient sign
criterion (`Masullo/Jordan.lean`), Codex reviewed both, a further Fable subagent suggested the
window on `ψ(x) - x` (`Masullo/ChebyshevWindow.lean`), and a Claude Opus subagent formalised all
three.
For `Masullo/BaezDuarte.lean`, Codex proposed the zero-exclusion test through Báez-Duarte's
natural approximant, a Claude Fable subagent reviewed it, and Claude formalised it.
For `Masullo/Modulation.lean` and `WeilExplicit/DensityWeighted.lean`, a Claude Fable subagent
proposed averaging the trace identity over modulations, Codex supplied the unconditional proof
from the existing density estimate, and Claude formalised it.
A Claude Fable subagent proposed its converse `trace_eq_of_integral_small`, Codex reviewed and
sharpened it to every modulation, and Claude formalised it.
A Claude Fable subagent surveyed the tree for shorter statements that subsume longer ones and
proved `Runs.ne_zero_of_dyadic_window`; Claude added it, with
`Landau.ContinuesMero.eq_empty_of_window_ge` and the removal of duplicated lemmas.
Codex audited the library for shorter shared proofs, among them one bump for Mellin nonvanishing
and the signed power-window theorem for every `θ ≥ 0`, and a Claude Opus subagent carried them out.
A Claude Fable subagent, reviewing the width forms of the Robin and Nicolas criteria, observed
that `Masullo/Window.lean` lacked the lower and signed bounds, and a Claude Opus subagent added
them.

For `WeilExplicit/Density*.lean`, Codex supplied the Carlson-type mollified mean-square argument
for the summability of reciprocal ordinates of the zeros to the right of `re s = σ > 1/2`. Claude
wrote the Lean proof; Codex replaced its Gaussian Fourier estimates by Plancherel
(`WeilExplicit/DensityFourier.lean`) and shortened the divisor, shell and integral arguments.
The method of Carlson (1920) is recalled; the source was not consulted.

## Pair of widths

Hassana Labs reviewed Masullo's manuscript (<https://hassana.io/music-of-the-primes/>) and published
Lean code (<https://github.com/leochlon/music-of-the-primes-lean>, Apache License 2.0) that does not
claim the Riemann hypothesis. It shows that for one pair of widths, equality of the strip limits for
its family of tests, under its counting and transform hypotheses, makes every coefficient in the
half-open band between them vanish. `trace_eq_trace_half_iff` in `Masullo/Trace.lean` is the analogue here for
the pair `a`, `1/2`; it was proved from the results of this repository, and no Hassana code was
copied.

## Nonnegative probes

`Masullo/Probe.lean` applies the window form of Landau's theorem to the translated functional of
Weil's explicit formula. OpenAI Codex proposed translating nonnegative tests, the window argument
and a bump adapted to each zero, in a form with constants tending to zero; Claude chose the form with
one constant per test and wrote the Lean. Codex reviewed it. The power-series precedent for the role
of positivity is the Vivanti–Pringsheim theorem.
Codex proposed in review the criterion with one probe, a real tilt of a bump that avoids the
countably many bad exponents, and a Claude Opus subagent formalised it (`windowBound_iff`).
Claude Fable proposed the width form of Bagchi's recurrence criterion (Steuding, *Value-Distribution
of L-Functions*, Theorem 8.3), Codex corrected the counting in review, and a Claude Opus subagent
formalised the sufficient direction (`trace_eq_efFunctional_of_selfRecurrent`).
Claude Fable observed in review that measure `T^(1-δ)` of good shifts suffices, and a Claude Opus
subagent generalised the proof (`trace_eq_efFunctional_of_sparselyRecurrent`).

## Mean square above 5/12

`Masullo/QRH/` follows the reduction in OpenAI, *The Quasi-Riemann Hypothesis* (5 October 2026),
from the mean-square estimate (A) of its Proposition 3.1 to the trace identity at every width above
5/12; only that part of the preprint was used. `meanSquareA_of_printedInputs` in
`Masullo/QRH/MeanSquare/Assembly.lean` derives (A), and `hasTrace_of_printedInputs` the trace
identity, from printed results that enter as named hypotheses with their exact sources:
Patterson's theta coefficients (Theorem 8.1, 1977), cubic reciprocity and the cube of the cubic
Gauss sum (Dunn–Radziwiłł), the quadratic Gauss sum of Deloup–Turaev (Theorem 1), and
the Bessel Mellin transform and vertical gamma bounds of the DLMF.
The quadratic large sieve of Goldmakher–Louvel (Theorem 1.1) is proved for the Eisenstein family
of modulus (72), whose characters have conductor b or bλ, in `Masullo/QRH/MeanSquare/Sieve*.lean`,
following their argument and Heath-Brown's (Acta Arith. 72, 1995) with Lemma 7.2 corrected. OpenAI
Codex found the correction on paper and Claude Fable reviewed it; Claude Opus and Sonnet subagents
wrote the Lean proof, and Codex reviewed its design and statements. The printed uniform-constant
form of their bound is false, so only the per-family case is stated. The transforms follow
Gao–Zhao's coordinates.
OpenAI Codex proved the reflection step and the Goldmakher–Louvel specialisation; Claude Opus
subagents proved the first Poisson pass, the majorant and the transfer estimate. Each was
reviewed by the other model, and Claude Fable audited the assembled chain.

## Quadratic Hecke families

Goldmakher and Louvel, *A quadratic large sieve inequality over number fields*, Definition 1 and
Remark 1, p. 194, specify the family axioms. The conductor in condition (3) belongs to the
primitive character inducing the product. The rank-one example and the prime exchange illustrate how the constant can depend on the family.
[Sieve, §1, (1) and §6](docs/gl-sieve/report.md#sec-6) · [Transfer examples, §2](docs/gl-sieve/structure.md#consequences) OpenAI Codex wrote the formalisation
under human direction. The prime exchange uses Mathlib's supply of primes congruent to one.
The estimates for the repeated columns use an elementary squarefree count and Mathlib's prime
counting estimates. [Goldmakher and Louvel](https://doi.org/10.1017/S0305004112000370)

The rational constructions assume `PrimitiveKroneckerCharacters` in
`Masullo/QRH/MeanSquare/RationalCharacter.lean`. It packages the primitive even Kronecker
character for each positive odd squarefree radicand, its value on odd arguments, and the product
law away from the conductors. H. L. Montgomery and R. C. Vaughan, *Multiplicative Number
Theory I. Classical Theory*, §9.3, p. 296, defines the quadratic discriminants. For a
positive odd squarefree radicand t, the discriminant d is t if t ≡ 1 mod 4 and 4t otherwise.
Theorem 9.13, p. 297, gives primitivity of n ↦ (d/n) modulo the absolute value of d.
Rule (iv), p. 296, gives (d/−1) = sgn(d), so positive d gives an even character on
generators of rational ideals. P. Moree, *On primes in arithmetic progression having a
prescribed primitive root. II*, MPIM 2008-111, §2, p. 3, gives the rules at −1 and 2
and the multiplicative extension used for products at even arguments.
[Montgomery and Vaughan, §9.3, pp. 296–297](https://doi.org/10.1017/CBO9780511618314) ·
[Moree, §2, p. 3](https://archive.mpim-bonn.mpg.de/id/eprint/3996/1/preprint_2008_111.pdf#page=3)

The rational comparison sieve is a separate analytic hypothesis,
`Rational.HeathBrownTheorem1`, from D. R. Heath-Brown, *A mean value estimate for real character
sums*, Acta Arith. 72 (1995), Theorem 1, p. 237. It also suffices directly for each fixed deletion.
[Heath-Brown, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7234.pdf#page=3)

Codex proved a transfer with a family-dependent constant. Its finite partition groups columns
by quotients of character values at almost all primes. The comparison proof partitions columns by their reciprocity sign rows on recurrent colours.
[Sieve, §3, (4)–(6)](docs/gl-sieve/report.md#eq-4)
`Comparison.SquarefreeConductorQuotients` assumes the consequence of the ray class exact sequence
in J. S. Milne, *Class Field Theory*, v4.03, Chapter V, Theorem 1.7, pp. 150–151. Two quadratic
characters of the same exact squarefree conductor have the same restriction to each residue-field
unit group, so their product factors through the finite ideal class group.
`Comparison.UnramifiedTwistEvaluation` assumes the ideal evaluation rule obtained from the
idèle description in Chapter V, Propositions 4.6–4.7, pp. 173–174, and the conductor on p. 158.
In both deductions, equality at almost all primes determines a ray character at a common
modulus. The approximation argument of Chapter V, Proposition 1.6, p. 150 supplies
integral representatives of every ray class avoiding an additional finite set of primes.
Lean proves the finite partition, the treatment of rows at the representatives' conductors,
and the transfer of the sieve inequality. Its bound allows the constant to depend on those
representatives. [Milne, ray classes](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=159) ·
[Milne, idèles](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=182)

For every nonzero modulus $`s`$, `Comparison.FiniteQuadraticTwists s` follows
from Milne's local unit calculation and ray class exact sequence. At an odd place
the principal units are squares and the residue-field unit group is cyclic.
Two quadratic characters with the same ramification support outside $`s`$ therefore
have unramified quotient outside $`2s`$. At each $`v\mid 2s`$, the units congruent
to 1 modulo $`\mathfrak p_v^{2v(2)+1}`$ are squares, so all quotients factor
through one finite ray class group. Evaluating each quotient on fixed uniformisers
gives a sign function on ideals prime to $`s`$ by multiplicativity. If the quotient
ramifies at a dyadic prime outside $`s`$, both original ideal characters vanish there.
The linear sieve takes $`s`$ to be `c * badRadical (comparisonBadPlaces hc)`, which
contains every dyadic prime in its support. Its partition bound counts all sign
vectors on the finite list.
[Milne, I §§1.7–1.9, pp. 22–23](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=31) ·
[V, Theorem 1.7, pp. 150–151](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=159) ·
[V, Propositions 4.6–4.7, pp. 173–174](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=182)

## Fixed-gcd estimates over number fields

The sieve notes and numerical checks are original work covered by the repository’s
[CC0 dedication](LICENSE.md). OpenAI Codex formalised the Kummer construction of §2
and the large-sieve argument of §§4–5, using the summation and transform bounds
from the archimedean appendix. Claude Fable reviewed the mathematical argument of §4 before this
formalisation. The proofs of the finite estimates, the main-term cancellation and the
iteration build on the Eisenstein proofs in this repository. The separation for the
dual secondary sum uses two finite differences on the grid of logarithmic column norms.
[Kummer construction, §2, (2)](docs/gl-sieve/report.md#sec-2) · [Fixed-gcd estimate, §4, (12a)](docs/gl-sieve/report.md#eq-12a) · [Iteration, §5, (16)](docs/gl-sieve/report.md#eq-16) · [Archimedean appendix, §1, (A1)–(A6)](docs/gl-sieve/archimedean.md#eq-a1)

The general number field sieve assumes eight consequences of the cited printed
results. In each case the deduction of the Lean statement is unformalised.
The comparison family uses the six hypotheses below, and the transfer uses the
two ray-character hypotheses described above.

| Lean hypothesis | Mathematical input and source |
| --- | --- |
| `KummerTameConductor` | For the chosen prime parameters, the local conductor exponent of a good squarefree index outside S is its multiplicity there. J. S. Milne, *Class Field Theory*, v4.03, I §1.9, p. 23, III Theorem 4.4(d) and Remark 4.5, pp. 113–114. [Local reciprocity and the tame symbol](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=122) |
| `KummerReciprocity` | Reciprocity for the good-ideal matrix of the chosen totally positive prime parameters, with sign the product of Hilbert pairings at S. Milne, III Remark 4.8, p. 115, V Theorem 5.3(a) and Example 5.4, p. 179. [Hilbert product formula](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=188) |
| `KummerRayRealisation` | This hypothesis combines three facts from J. S. Milne, *Class Field Theory*, v4.03. The quadratic idèle character for a totally positive parameter x has local component (x, ·)ᵥ by III, Remark 4.5, p. 114. Its passage to a ray class character uses V, Theorem 5.3(a), p. 179, and Propositions 4.6–4.7, pp. 173–174. The primitive finite conductor is the product of the local conductor powers by V, Remarks 3.8 and 3.28, pp. 158 and 165. [Local Hilbert symbol](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=123) · [Idèles and ray class characters](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=182) · [Conductor](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=167) |
| `ShortIntervalPrimes` | The prime ideal theorem after deleting primes dividing a fixed nonzero modulus gives at least y/(14 log y) good prime ideals in (y,4y/3] for all sufficiently large y. The same input at 2y/3 supplies the second interval. J.-P. Serre, *Lectures on N_X(p)*, Taiwan lectures (2011), §3.1.2, Theorem 3.1, p. 24. [Prime ideal theorem](https://www.college-de-france.fr/media/professeurs-honoraires/UPL6386850193290496047_cours_Taiwan_avril__10juin_2011__5.pdf#page=24) |
| `QuadraticHeckeSummation` | The summation identity specialises Goldmakher and Louvel, *A quadratic large sieve inequality over number fields*, arXiv:1112.1642v2, §3, (3.1), p. 5, and Lemma 3.2, p. 6, to primitive nonprincipal quadratic characters of root number +1. The unpublished archimedean appendix derives the √F bound uniform in the positive scale from [(A2)](docs/gl-sieve/archimedean.md#eq-a2 "Archimedean, §1"), where F is the conductor norm. [Hecke summation](https://arxiv.org/pdf/1112.1642v2#page=6) |
| `SquareWeightSummation` | The unpublished archimedean appendix derives the full replacement for Goldmakher and Louvel's Lemma 3.1, including the square-weight identity [(8)](docs/gl-sieve/report.md#eq-8 "Report, §4"), its residues and the bounds [(A1)](docs/gl-sieve/archimedean.md#eq-a1 "Archimedean, §1"), [(A4)](docs/gl-sieve/archimedean.md#eq-a4 "Archimedean, §1")–[(A6)](docs/gl-sieve/archimedean.md#eq-a6 "Archimedean, §1"). It uses the zeta functional equation in Goldmakher and Louvel, §3, (3.6)–(3.7), p. 6, and Stirling's formula in R. Askey and R. Roy, “Gamma Function”, *NIST Handbook of Mathematical Functions*, §5.11(i), (5.11.3), (5.11.9), pp. 140–141. [Zeta functional equation](https://arxiv.org/pdf/1112.1642v2#page=6) · [Stirling estimates](https://dlmf.nist.gov/5.11) |

Goldmakher and Louvel's Lemma 3.1 (p. 6) assumes a smooth, compactly supported
test function $`h`$. Its $`\delta_{d=2}`$ term occurs only in degree two. The dual square
weight $`H(x^2)`$ has noncompact support. For this weight the contour shift in [(A4)](docs/gl-sieve/archimedean.md#eq-a4 "Archimedean, §1")
gives the residue $`-2^{r_1+r_2-1}(\mathop{\mathrm{Res}}_{s=1}\zeta_k(s))\widetilde W[(1)](docs/gl-sieve/report.md#eq-1 "Report, §1")`$
at $`s=0`$. It is nonzero in every signature since the zeta residue and the sieve
weight's Mellin moment $`\widetilde W[(1)](docs/gl-sieve/report.md#eq-1 "Report, §1")`$ are both positive.
[Goldmakher and Louvel, Lemma 3.1 and (3.6)–(3.7)](https://arxiv.org/pdf/1112.1642v2#page=6)

The analytic hypotheses give the summation identities and absolute convergence that the
classical functional equations, polynomial strip growth and Stirling estimates supply.
Mathlib provides the residue of the uncompleted Dedekind zeta function and its ideal-count
asymptotic. The Lean proofs derive the needed ideal and divisor bounds and the finiteness
of the local square-class groups. The fixed-gcd error bound takes the two reduced matrix
bounds as variables, exactly as in [(12a)](docs/gl-sieve/report.md#eq-12a "Report, §4"). Its Kummer specialisation uses only
`KummerTameConductor` and `SquareWeightSummation` for the supplied prime parameters,
pairings and uniformisers. `kummerDefinitionOne` uses the two class field reciprocity
and conductor inputs together with `KummerRayRealisation`.

The totally positive prime parameters are constructed in Lean using Mathlib's finiteness
of the ordinary class group and the finite set of sign patterns at real places.
Codex formalised the two summations on the original gcd fibre [(9)](docs/gl-sieve/report.md#eq-9 "Report, §4"), with all five
signed divisor sums, both integrals and a bound on the accumulated tails. The
row blocks use [2ʲ, 2ʲ⁺¹), which partitions the full cutoff including the unit.
The uniform error estimates, cancellation [(14)](docs/gl-sieve/report.md#eq-14 "Report, §5") and the boundary estimates prove
the replacement for Proposition 5.2 given by [(15)](docs/gl-sieve/report.md#eq-15 "Report, §5") in §5 of the sieve notes.
Lean proves the initial shell exponent 2 and sums over gcds and local profiles
before the improvement [(16)](docs/gl-sieve/report.md#eq-16 "Report, §5") and iteration.
[Expansion of (9)](Masullo/QRH/MeanSquare/General/GcdExpansion.lean) ·
[Proposition 5.2](Masullo/QRH/MeanSquare/General/PropositionFiveTwo.lean) ·
[Improvement and iteration](Masullo/QRH/MeanSquare/General/FromProposition.lean)

`General.kummerFamilySieve` uses the six named inputs in the table to give [(1)](docs/gl-sieve/report.md#eq-1 "Report, §1").
`General.numberFieldFamilySieve` selects the prime parameters for the given
nonzero modulus and applies the previously proved transfer. It additionally uses
`Comparison.SquarefreeConductorQuotients` and `Comparison.UnramifiedTwistEvaluation`
from the ray class results of Milne cited above. The Lean constant depends on the family
through the representatives and their conductors in `familySieve_acrossModuli`.

Under the named inputs above, `General.numberFieldFamilySieve_narrow` proves the bound
with factor $`C_{k,c,\varepsilon}L`$ from the two recurrent-prime conditions of §1.
For a recurrent prime $`q`$ and a test prime $`p`$ outside $`c`$, the proof chooses a prime
of the colour of $`q`$ avoiding $`p`$, $`q`$ and the conductor of $`\chi_p`$. Reciprocity makes
its column unramified at $`p`$. The prescribed product conductor and
`Comparison.UnramifiedTwistEvaluation` then give $`\chi_q(p)=0`$ exactly when $`p=q`$.
`Comparison.NarrowFamily.signRowCount_eq` identifies $`L`$ with the number of distinct
reciprocity sign rows on recurrent colours. Full GL Definition 1 gives the special case
`General.numberFieldFamilySieve_linear`. The paper allows real sign characters at infinity.
Lean’s `QuadraticColumns` uses a finite ray modulus and requires trivial infinite type.
[Recurrent-prime hypotheses, §1](docs/gl-sieve/report.md#sec-1) ·
[Uniform estimate, §1, (L1)–(L2)](docs/gl-sieve/linear.md#eq-l1) ·
[Prime columns, §3, (L3)](docs/gl-sieve/linear.md#eq-l3)

The transfer uses `Comparison.FiniteQuadraticTwists` and `Comparison.UnramifiedTwistEvaluation`.
The Kummer sieve at half the requested exponent and the ideal divisor bound control
the rows at the conductor of each twist.
[General sieve](Masullo/QRH/MeanSquare/General/Sieve.lean) ·
[Transfer inputs](#quadratic-hecke-families)

## Even-order Hecke families

GL Definition 1 allows orders dividing n. The Gaussian counterexample to Remark 3 and
Corollary 1.2 persists when every column has order four. The quotient test (P) detects the
exact powered conductor. It implies the recurrent-prime test (R), which suffices for
the primitive half-power sieve. [Goldmakher and Louvel, arXiv:1112.1642v2, §1](https://arxiv.org/pdf/1112.1642v2#page=2) ·
[Counterexample, §2, (C2)](docs/gl-sieve/cor12.md#eq-c2) ·
[Quotient test, §1, (P)](docs/gl-sieve/local-axiom.md#eq-p) ·
[Recurrent-prime sieve, §3, (H3)](docs/gl-sieve/local-axiom.md#eq-h3)

The untwisted example uses the Kummer character, conductor, reciprocity, and
short-interval prime inputs described above. The exact-order variant uses the
quadratic specialisation of the residue construction and one more input,
`CyclotomicQuartic`. Milne’s (8.15) and Example 8.18 give the cyclotomic Frobenius as the norm
modulo 16. The character sending 5 to i has value i at (2+i) and factors
through the ray group at (16). The named hypothesis supplies these Artin
data. Lean proves the order after twisting, cancellation in the quotient,
the common primitive square, and the failure of the inequality in both power
conventions. [Milne, *Algebraic Number Theory*, (8.15), p. 142](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=144) ·
[Example 8.18, p. 143](https://www.jmilne.org/math/CourseNotes/ANT.pdf#page=145)

Three hypotheses describe an abelian group of idèle characters of trivial
infinite type in terms of its primitive ideal characters. `RayRealisation`
supplies primitive realisation and uniqueness from values at almost all
primes. `UnramifiedAgreement` identifies an ideal value with evaluation on an
idèle lift away from its conductor. Both are consequences of Milne, *Class
Field Theory*, V, Proposition 1.6, p. 150 and Propositions 4.6–4.7, pp.
173–174. `ConductorByUnits` expresses the conductor exponent as the first
unit filtration level killed by the local character, from V, Remarks 3.8
and 3.28, pp. 158 and 165. The analytic and comparison inputs for the
recurrent sieve are the same as for the linear quadratic sieve above.
[Milne, ray groups](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=159) ·
[Conductors](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=167) ·
[Idèles and ideals](https://www.jmilne.org/math/CourseNotes/CFT.pdf#page=182)

The residue application parameterises the missing ideal symbol and finite ray
class group. The colours are the quotient of that group by its n-th powers. The half-power conductor
and sign give the input to BGL Lemma 3.5 after (3.10).
[Residue conductor, §4, (H4)](docs/gl-sieve/local-axiom.md#eq-h4) ·
[BGL application, §4](docs/gl-sieve/cor12.md#sec-4)

The following hypotheses are derived forms of the cited results.

| Lean hypothesis | Source and use |
| --- | --- |
| `RayRepresentatives` | BGL v1, Appendix II, p. 20. The radicand has the class of the chosen representative at S. Its valuations off S are the index valuations modulo n. [BGL construction](https://arxiv.org/pdf/1112.1650v1#page=20) |
| `KummerArtinRay` | Sharifi, *Algebraic Number Theory*, Definition 9.3.2 and Proposition 9.3.4, p. 195, Lemma 10.10.5, p. 256, with Milne’s ray realisation above. This input identifies the Kummer character on local units and supplies its primitive ray model. BGL’s choices give one Artin character since the ratio is trivial at S, unramified elsewhere, and the S-ideal class group is trivial. [Local symbol](https://www.math.ucla.edu/~sharifi/notes/algnum.pdf#page=195) · [Frobenius evaluation](https://www.math.ucla.edu/~sharifi/notes/algnum.pdf#page=256) |
| `TameUnitFormula` | Sharifi, Theorem 9.3.8, p. 197, on local units. Reduction to the cyclic residue group gives the inverse power with exponent (Np−1)/n, raised to the radicand valuation. Lean derives its exact order on an index prime. [Tame symbol](https://www.math.ucla.edu/~sharifi/notes/algnum.pdf#page=197) |
| `HilbertProductFormula` | Sharifi, Lemma 10.10.7 and Theorem 10.10.8, p. 257. The input is the coprime-support specialisation after evaluating the good-place factors. Lean replaces the bad-place radicands by class representatives and proves reciprocity. [Product formula and reciprocity](https://www.math.ucla.edu/~sharifi/notes/algnum.pdf#page=257) |
| `SymbolPowering` | Acting on the h-th power of an n-th root in Sharifi, Definition 9.3.2 and Proposition 9.3.4, p. 195, identifies the powered sign with the product of quadratic Hilbert symbols at S. Only this sign identification needs the additional symbol of degree two. [Action on radicals](https://www.math.ucla.edu/~sharifi/notes/algnum.pdf#page=195) |
