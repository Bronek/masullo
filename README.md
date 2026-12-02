# Masullo in Lean

A Lean 4 formalisation of some analysis around the trace-formula approach to the Riemann hypothesis
in Masullo, "The Music Of The Primes", which builds on work of Connes and Meyer.

**This is not a proof of the Riemann hypothesis**, and nothing here restricts the location of any
zero of zeta. The project set out to build such a proof along these lines. What it has is the
spectral side, in the simplest case (the Riemann zeta function, no logarithmic factor in the
weight), a reduction of the trace identity above width 5/12 to printed results that enter as
hypotheses, and a precise statement of what is missing. It is independent of Masullo and is not
endorsed by the author of that work.

## What is proved

`W a` is the space of functions on the line, in the logarithmic variable, that are square integrable
with weight `2 cosh(2au)`, and `V a` is the closed span in it of theta functions built from even
Schwartz functions `f` with `f(0) = 0` and `∫ f = 0`. Test functions are smooth with compact support
in `(1, ∞)`. Zeros are those of zeta in the open critical strip, counted with multiplicity, and their
distance is measured from the critical line. For every `a > 0`:

| Result | Declaration |
|---|---|
| `V a` is the space cut out by the zeros at distance less than `a` from the critical line | `V_eq_J` in `Masullo/Synthesis.lean` |
| Scaling by a test function is trace class on `W a / V a`, with trace the sum over those zeros | `exists_hasTrace_induced` in `Masullo/Trace.lean` |
| That trace is Weil's functional for every test function iff no zero has distance at least `a` | `trace_eq_efFunctional_iff` in `Masullo/Trace.lean` |

At `a ≥ 1/2` the trace is Weil's functional unconditionally (`hasTrace_of_half_le`).
At any width, the difference between Weil's functional at the translate of `φ` by `t` and the trace
is the sum over the finitely many zeros in the strip at distance at least `a` and height at most
`T`, up to an error of at most `C e^(t/2) / (1 + T²)`, where `t, T ≥ 0` and `C` depends on `φ` only
(`exists_bound` in `Masullo/Tail.lean`).

On average over modulations the trace identity holds at every positive width with a power saving,
unconditionally. Let `φ^τ(x) = x^(iτ) φ(x)` and `κ = min(a/2, 1/8)²/3`. The mean over
`τ ∈ [-T, T]` of the absolute difference between Weil's functional at `φ^τ` and the trace at width
`a` is at most `C T^(-κ) log²(2T)` for `T ≥ 2`, with `C` depending on `a` and `φ`
(`mean_modulate_le` in `Masullo/Modulation.lean`). It is a consequence of the zero-density estimate
and excludes no zero: on paper, a single zero off the critical line contributes `O(1/T)` to the
mean. The exponent cannot reach 1 for a test with a nonzero discrepancy: if the unnormalised
integral over `[-T, T]` falls below every `ε > 0` at arbitrarily large `T`, the identity holds at
every modulation of `φ` (`trace_eq_of_integral_small`), since the integrand is continuous.

One sufficient condition is arithmetic. Let `G(x) = ∑_{n ≤ x} Λ(n)(x/n - 1) - x log x + (1 + γ)x`,
and fix real numbers `θ ≥ 0`, `δ > 0` and `C`. Suppose there are arbitrarily large `Y` for which
`G(x) ≤ C x^θ` for every real `x` in `[Y, Y^(1+δ)]`. Then zeta has no zero with real part greater
than `θ` (`riemannZeta_ne_zero_of_window` in `Masullo/Window.lean`), so the trace identity holds
for every test function at every positive width `a > θ - 1/2` (`trace_eq_efFunctional_of_ne_zero`).
The lower bound `G(x) ≥ -C x^θ` on such windows gives the same conclusion
(`riemannZeta_ne_zero_of_le_window`), and so does either bound with the side chosen for each window
(`riemannZeta_ne_zero_of_signed_windowSum`). No such bound with `θ < 1` is proved here.

A variant needs no main term. Let `R(y) = max(1/y - 1, 0)`, `w(y) = R(y) - 3R(2y) + 2R(4y)`, which
is nonnegative, `P(X) = ∑_{n ≤ X} Λ(n) w(n/X)` and `D(X) = P(2X) - 2P(X)`. If `D(x) ≤ C x^θ` on such
windows, or if `D(x) ≥ -C x^θ` on them, the same conclusions hold
(`riemannZeta_ne_zero_of_dyadicDiff_le` and `riemannZeta_ne_zero_of_le_dyadicDiff` in
`Masullo/Dyadic.lean`). The side may also change with `Y`: it suffices that one of the two bounds
holds on each such window (`riemannZeta_ne_zero_of_signed_window`), since one side then occurs on
arbitrarily late windows. Both bounds hold at `θ = 1`; neither is proved for any `θ < 1`.

Fixed-ratio windows also suffice, at the cost of the exact exponent. If there are `R > 1`,
`θ < 1` and arbitrarily large `Y` such that `D(x) ≥ -C x^θ` on all of `[Y, RY]`, or
`D(x) ≤ C x^θ` on all of it, then some zero has maximal real part or every zero has real part at
most `max(θ, 1/2)` (`exists_rightmost_of_bound` in `Masullo/Runs.lean`). Either way the trace
identity holds for every test function at some positive width below `1/2`
(`trace_width_of_bound`). Conversely, on paper, such a width gives such a bound by the explicit
formula, so this condition has exactly the strength of the trace gap. Sign runs are the case
`C = 0`; on paper they are equivalent to the maximal real part being attained, which is stronger.
The analytic input, that the zeros right of each line `re s = σ > 1/2` have summable reciprocal
ordinates, is proved in `WeilExplicit/Density.lean`. The bound holds at `θ = 1`
(`Controls.bound_at_exponent_one`); neither it for any `θ < 1` nor such runs is proved here.
A mean over `[Y, 2Y]` of one sign of `Q(x) = ψ(2x) - 5ψ(x) + 8ψ(x/2) - 4ψ(x/4)`, with `ψ`
Chebyshev's function, also suffices: a bound `C Y^θ` with `θ < 1` for arbitrarily large `Y`
gives the bound above on windows of ratio `√2` (`trace_width_of_mean` in `Masullo/Mean.lean`).
The primes can be removed altogether. Let `L(x) = ∑_{n ≤ x} λ(n)` with `λ(n) = (-1)^Ω(n)` the
Liouville function. For `θ ≥ 1/2`, a one-sided bound `L(x) ≤ C x^θ`, or `L(x) ≥ -C x^θ`, on
`[Y, Y^(1+δ)]` for arbitrarily large `Y` rules out zeros with real part greater than `θ`
(`riemannZeta_ne_zero_of_windowBound` in `Masullo/Liouville.lean`). Its exponent is exact: on
paper the Riemann hypothesis gives the bound for every `θ > 1/2`. Such zeros are also ruled out
by a bound `C x^θ` on the integral from `Y` to each `x` in the window of the positive part of one
sign of the increments `(L(t+h) - L(t))/h`, with `h ≤ Y^θ` and the sign fixed per window
(`riemannZeta_ne_zero_of_meanBound`). Its exponent is not faithful: the bound is expected only
for `θ` above about `2/3`, so it is a quasi-Riemann-hypothesis criterion. Both hold at `θ = 1`.
The same window argument applies to any `b` with `|b(n)| ≤ 1` whose Dirichlet series is `K/ζ`,
with `K` holomorphic on `re s > θ` and nonzero at the zeros of zeta there
(`riemannZeta_ne_zero_of_windowBound` in `Masullo/DirichletWindow.lean`), a case of Kaczorowski
and Pintz (1986). The Liouville criterion is the instance `K(s) = ζ(2s)`; the Möbius case `K = 1`
gives the same conclusion from a one-sided window bound on the Mertens function
`M(x) = ∑_{n ≤ x} μ(n)` for every `θ ≥ 0` (`riemannZeta_ne_zero_of_mertensWindow`). It has the
strength of the same zero-free strip. Sampling at perfect powers suffices: for `θ ≥ 1 - 1/m`, the
bound at the `m`-th powers in each window gives it at every point of the window with a larger
constant (`PowerWindowBound.windowBound`, `riemannZeta_ne_zero_of_mertensPowerWindow`); for the
Mertens function at the squares with `θ = 1/2` the conclusion is the Riemann hypothesis. For the
Jordan totient of order `-τ`, `b = μ * n^(-τ)` with `0 ≤ τ ≤ 1` and `K(s) = ζ(s + τ)`, a sign alone
suffices: one sign of `∑_{n ≤ x} b(n)` on late windows rules out zeros with real part greater
than `1 - τ` (`riemannZeta_ne_zero_of_jordanSign` in `Masullo/Jordan.lean`). On paper, eventual
negativity for some `0 < τ < 1` is equivalent to a zero-free strip `re s > 1 - η`. Chebyshev's
function fits the same argument: a window bound on `ψ(x) - x` with `θ ≥ 0` rules out zeros with
real part greater than `θ` (`riemannZeta_ne_zero_of_psiWindow` in `Masullo/ChebyshevWindow.lean`).
Möbius sums give another criterion, through Báez-Duarte's natural approximant. With `μ` the
Möbius function, `g_N = ∑_{k ≤ N} μ(k)/k` and
`E_N(x) = 1 + ∑_{k ≤ N} μ(k){1/(kx)} - N g_N {1/(Nx)}` for `0 < x ≤ 1`, `E_N` vanishes on
`(1/N, 1]` and its Mellin transform at each zero `ρ` with `re ρ > 0` is `1/ρ` for every `N ≥ 1`.
So for `σ > 0`, a bound `∫_0^1 |E_N(x)| x^(σ-1) dx ≤ C` for arbitrarily large `N` rules out zeros
with real part greater than `σ` (`riemannZeta_ne_zero_of_mellinBound` in `Masullo/BaezDuarte.lean`),
hence the trace identity at every positive width `a > σ - 1/2`. The bound holds at `σ = 1`
(`Controls.mellinBound_one`, constant 3); it is not proved here for any `σ < 1`, and no converse
is formalised.

Recurrence is another sufficient condition. Suppose that for every closed disc `K` in
`θ < re s < 1`, every `ε > 0` and every `δ > 0`, the shifts `τ ∈ [0, T]` with
`‖ζ(s + iτ) - ζ(s)‖ < ε` on all of `K` have measure at least `T^(1-δ)` for arbitrarily large `T`.
For `θ ≥ 1/2` this rules out zeros with real part greater than `θ`, hence the trace identity at
every width `a > θ - 1/2` (`trace_eq_efFunctional_of_sparselyRecurrent` in
`Masullo/Recurrence.lean`). Positive upper density, measure at least `cT` for some `c > 0`, is a
special case (`trace_eq_efFunctional_of_selfRecurrent`); its converse is Bagchi's theorem in
Steuding's width form and is not formalised. Neither condition is proved for any `θ < 1`.

A further condition is equivalent rather than sufficient. For a test function `φ` let `L_φ(t)` be
Weil's functional at the translate of `φ` by `t` in the logarithmic variable. Fix `a ≥ 0` and
`δ > 0`. Consider the condition that every nonnegative `φ` has a constant `C` such that for
arbitrarily large `U`, `L_φ(t) ≤ C e^(at)` for all `t ≥ 0` in `[U, (1+δ)U]`. It holds iff the
trace identity holds for every test function at every width `a' > a`
(`trace_eq_efFunctional_iff_probeBound` in `Masullo/Probe.lean`), and for `a = 0` iff the Riemann
hypothesis holds. At `a = 1/2` it holds unconditionally, and it is not proved unconditionally for
any smaller `a`; under the hypotheses `PrintedInputs` below it holds at `a = 5/12`
(`hasTrace_of_printedInputs` with `trace_eq_efFunctional_iff_probeBound`). One probe suffices:
some nonnegative `φ` has transform nonzero at `ρ - 1/2` for every zero `ρ` in the strip
(`TestFunction.exists_nonneg_forall_hat_ne_zero`), and for any such `φ` its bound alone is
equivalent to there being no zeros at distance more than `a` from the critical line
(`windowBound_iff`, `exists_windowBound_zero_iff_riemannHypothesis`).

The second library, `WeilExplicit`, proves Weil's explicit formula for twice continuously
differentiable test functions of compact support (`explicit_formula`), and on the way a zero count,
the inverse-square sum over zeros and heights at which `ζ'/ζ` is `O(log²)` (`good_heights`). It does
not depend on `Masullo` and can be used separately.

## Above width 5/12, conditionally

The smoothed form of Landau's criterion applies to `b = μ ∗ χ₃μ`, whose Dirichlet series is the
inverse of the Dedekind zeta function of `ℚ(√-3)`: for `β ≥ 0`, a bound `O(D^β)` on its sums
smoothed by every smooth weight of compact support in `(0, ∞)` gives the trace identity at every
width `a > max(0, β - 1/2)` (`hasTrace_of_smoothedBound` in `Masullo/Smoothed.lean`). The prime-row
consequence (A) of Proposition 3.1 of OpenAI, *The Quasi-Riemann Hypothesis* (5 October 2026), a
mean square over the prime ideals of the Eisenstein integers, gives that bound for every
`β > 11/12` (`Masullo/QRH/StageB.lean`, with the ideal Möbius function in
`Masullo/QRH/IdealMoebius.lean`), hence the trace identity at every width `a > 5/12`
(`hasTrace_of_meanSquareA`). Estimate (A) is derived in turn from the six fields of
`PrintedInputs` (`meanSquareA_of_printedInputs` and `hasTrace_of_printedInputs` in
`Masullo/QRH/MeanSquare/Assembly.lean`):

- `theta`: Patterson's cubic theta series (1977), Theorem 8.1;
- `cubicReciprocity`: cubic reciprocity with its supplementary laws, Dunn and Radziwiłł (2024),
  (1.4)–(1.5);
- `cubicGaussCube`: the cube of the cubic Gauss sum, Dunn and Radziwiłł (2024), (1.7)–(1.8);
- `quadraticGauss`: the reciprocity for quadratic Gauss sums of Deloup and Turaev (2007), Theorem 1;
- `besselMellin`: the Mellin transform of the modified Bessel function, DLMF 10.43.19;
- `gammaVertical`: the uniform vertical asymptotic of the gamma function, DLMF 5.11.9.

The result is conditional on these inputs, and none of them is proved here. The quadratic large
sieve of Goldmakher and Louvel (2013), Theorem 1.1, is proved here for the Eisenstein family with
`c = (72)`, from `quadraticGauss` alone (`eisensteinGoldmakherLouvel_of_deloupTuraev` in
`Masullo/QRH/MeanSquare/SieveFinal.lean`). The proof follows theirs with Lemma 7.2 corrected, and
its constant depends on the family.
Sources and contributions are in
[CREDITS.md](CREDITS.md#mean-square-above-512).

## Quadratic Hecke families and sieve constants

Over ℚ with modulus (4), every positive integer cutoff X admits a Goldmakher–Louvel Definition 1
family whose entire sieve matrix through X consists of ones. The constant vector forces
C ≥ X^(1−2ε)/648 in their Theorem 1.1. Thus for 0 < ε < 1/2 every proposed common constant
fails at all sufficiently large cutoffs, with the family allowed to vary with the cutoff.
The construction deletes small primes from each radicand. It preserves coprime index
multiplication on odd rows, and the conductor divides four times the index.
For each *fixed* deletion, `deletionSieve` proves the bound directly from Heath-Brown's Theorem 1
by grouping the columns by their deleted divisor.
[Rank-one block and quantifiers](Masullo/QRH/MeanSquare/RationalRankOne.lean) ·
[Fixed-deletion sieve](Masullo/QRH/MeanSquare/FamilySieveSpecializations.lean)

The following variations also satisfy Definition 1 at (4). Here b denotes the positive generator
of an admissible index and f its conductor norm. Each construction assumes the primitive
Kronecker characters of positive fundamental discriminant, stated as `PrimitiveKroneckerCharacters`.
Lean proves reciprocity for the constructed families, the equal-class product condition and the
counts used in the lower bounds.

| Additional condition | Consequence for the required constant |
| --- | --- |
| Distinct primitive columns and coprime index multiplication on odd rows | The entire block through X can still consist of ones, giving C ≥ X^(1−2ε)/648. [Prime exchange](Masullo/QRH/MeanSquare/RationalPrimeExchange.lean) |
| b divides f for every admissible b | At M = N = 2X the prime columns in (X, 2X] coincide, forcing C(4X²)^ε ≥ X/(288 log X). [Lower conductor support](Masullo/QRH/MeanSquare/RationalLowerSupport.lean) |
| b/2 ≤ f ≤ 8b for every admissible b | At M = N = Y = 4X² a set of prime-pair columns gives C(Y²)^ε ≥ X/(576 log X). This excludes a uniform constant for 0 < ε < 1/4. [Comparable norms](Masullo/QRH/MeanSquare/RationalComparable.lean) |
| Every odd prime column has the usual conductor and the usual values on odd rows | Composite columns can still coincide, forcing C(X²)^ε ≥ X/1296 at M = N = X. [Prime columns](Masullo/QRH/MeanSquare/RationalPrimeColumns.lean) |

For a fixed family, `Comparison.familySieve_acrossModuli` transfers the full-cutoff estimate
from one Definition 1 family to any other over the same number field. The two nonzero moduli may
differ. The proof assumes that only finitely many character quotients occur at equal squarefree
conductor and that twists satisfy the ideal evaluation rule away from their conductors.
The Lean constant depends on the families through the chosen representatives and their
conductors. The linear bound $`C_{k,c,\varepsilon}L`$ is proved below. [Sieve, §1, (1) and §3, (4)–(6)](docs/gl-sieve/report.md#eq-1)
[Arithmetic hypotheses](Masullo/QRH/MeanSquare/FamilyComparison.lean) ·
[Transfer theorem](Masullo/QRH/MeanSquare/FamilySieveTransfer.lean)

Over ℚ(ω), `eisensteinFamilySieve` takes the existing (72) family as the comparison and uses
Deloup–Turaev Theorem 1 together with the two ray-character facts. Over ℚ,
`Rational.rationalFamilySieve` uses the Jacobi-symbol sieve of Heath-Brown, the primitive
Kronecker characters and the same two facts. Both conclusions cover every nonzero target modulus
and all real cutoffs M, N ≥ 1. [Field specialisations](Masullo/QRH/MeanSquare/FamilySieveSpecializations.lean) ·
[Sources for the arithmetic hypotheses](CREDITS.md#quadratic-hecke-families)

## The quadratic large sieve over a number field

For each number field k, nonzero modulus c and ε > 0, `General.numberFieldFamilySieve_narrow`
gives one constant C for all families satisfying `Comparison.NarrowFamily`, under the named
analytic and arithmetic inputs in CREDITS. Their deductions from the cited printed results
remain unformalised.

For each squarefree ideal b prime to c, let $`\chi_b`$ be a primitive quadratic character
of order dividing two, extended by zero on ideals meeting its conductor. Fix a colouring
of these indices by a finite set. A colour is recurrent if infinitely many primes outside
c have that colour. For each prime q coprime to bc whose colour is recurrent, reciprocity
gives $`\chi_b(q)=s\chi_q(b)`$, where the sign $`s=\pm1`$ depends only on the colours of b
and q. This equality includes zeros. For distinct primes q and q′ outside c of
the same recurrent colour, the primitive product character has conductor qq′.

`Comparison.NarrowFamily.signRowCount_eq` identifies L with the number of distinct rows
of reciprocity signs restricted to recurrent colours. For all real M, N ≥ 1 and all complex
coefficients z,

```math
\sum_{\mathrm N a\le M}^{\ast}\left|\sum_{\mathrm N b\le N}^{\ast}z_b\chi_b(a)\right|^2
\le C L (MN)^\varepsilon(M+N)\sum_{\mathrm N b\le N}^{\ast}|z_b|^2 .
```

Both sums run over squarefree integral ideals prime to c. `General.kummerFamilySieve`
gives the comparison estimate from the two summation formulas with their bounds,
the tame conductor, ray realisation, Kummer reciprocity and the short-interval
prime ideal count. The linear transfer uses the finite list of quadratic twists unramified
outside the fixed bad places and the ideal evaluation rule. Once the bad-prime part of the
row is fixed, each column contributes to at most as many row parts as it has divisors.
The ideal divisor bound absorbs this cost at ε/2.

Lean's `QuadraticColumns` requires trivial infinite type. Its finite ray character
is trivial on every principal ideal with an integral generator congruent to 1 modulo
the conductor, regardless of the generator’s real signs. The paper allows arbitrary real
signs for the target characters. `Comparison.NarrowFamily.recurrentComparison` derives
the prime support, transpose values and finite sign rows used by the transfer. Full GL
Definition 1 supplies the colouring and signs through `Comparison.narrowFamily_of_quadratic`, giving
`General.numberFieldFamilySieve_linear` as a corollary.
[Recurrent-prime hypotheses, §1](docs/gl-sieve/report.md#sec-1) ·
[Uniform estimate, §1, (L1)–(L2)](docs/gl-sieve/linear.md#eq-l1) ·
[Twisted row identity, §5, (L5)](docs/gl-sieve/linear.md#eq-l5)

The unpublished archimedean appendix derives the uniform √F bound in
`QuadraticHeckeSummation`, where F is the conductor norm. It also derives the whole
of `SquareWeightSummation`, which replaces Goldmakher and Louvel's Lemma 3.1 for
the direct and dual square weights. [Archimedean appendix, §1, (A1)–(A6)](docs/gl-sieve/archimedean.md#eq-a1) ·
[Sign rows](Masullo/QRH/MeanSquare/FamilySignRows.lean) ·
[Twisted blocks](Masullo/QRH/MeanSquare/FamilyTwistSieve.lean) ·
[Headline theorems](Masullo/QRH/MeanSquare/General/Sieve.lean) ·
[Sources and precise hypotheses](CREDITS.md#fixed-gcd-estimates-over-number-fields)

The theorem `kummerFixedGcdEstimate` proves the fixed-gcd bound [(12a)](docs/gl-sieve/report.md#eq-12a "Report, §4")
for all five Kummer error sums at one gcd and one row block over any number field.
Its direct sums start with divisors of sgbc, and its dual sums use the conductor norm N(bc).
The bound retains the divisor range for each term, the geometric mean of the two reduced
sieve bounds, the secondary ideal count and
the signature-dependent power of the logarithm. The two logarithmic derivatives of
the dual kernel suffice to separate its column dependence by finite differences.
[Kummer fixed-gcd theorem](Masullo/QRH/MeanSquare/General/KummerFixedGcd.lean) ·
[Five arithmetic sums](Masullo/QRH/MeanSquare/General/ArithmeticErrors.lean) ·
[Dual kernel](Masullo/QRH/MeanSquare/General/SecondaryKernel.lean)

* Lean proves the linear ideal count, the ideal divisor bound, finiteness of the square-class
  group at every finite place (including places above 2), and finiteness of their product
  over the bad set. [Ideal counts](Masullo/QRH/MeanSquare/General/IdealCount.lean) ·
  [Local square classes](Masullo/QRH/MeanSquare/General/SquareClasses.lean)
* For supplied prime parameters and local Hilbert pairings, Lean proves multiplicativity,
  the uniformiser separation [(2)](docs/gl-sieve/report.md#eq-2 "Report, §2"), the exact product conductor on coprime equal-profile
  columns from the tame conductor input, and transposition with a factor equal to the
  order of the bad-place profile group from reciprocity. The short-interval
  prime ideal count gives row enlargement. The idèle-to-ray-class correspondence supplies
  primitivity of each individual column. With that input `kummerDefinitionOne` verifies
  all three family conditions. [Definition 1](Masullo/QRH/MeanSquare/General/KummerFamily.lean) · [Uniformiser signs](Masullo/QRH/MeanSquare/General/LocalValues.lean) ·
  [Conductors](Masullo/QRH/MeanSquare/General/Kummer.lean) ·
  [Kummer matrix](Masullo/QRH/MeanSquare/General/KummerMatrix.lean)
* Taking [(7)](docs/gl-sieve/report.md#eq-7 "Report, §4"), [(8)](docs/gl-sieve/report.md#eq-8 "Report, §4") and the transform bounds as hypotheses, Möbius inversion gives the
  unrestricted dual sum at a fixed coprime equal-profile pair, its bound with factor
  τ(m)√F, and the coprime square sum [(11)](docs/gl-sieve/report.md#eq-11 "Report, §4") with its two residues. Summing the unrestricted
  kernel over a reduced P-shell costs at most Cτ(m)P² times the coefficient energy,
  giving the boundary estimate used when K < 1.
  The three divisor ranges admit an error at most Cₙτ(m)/Ξⁿ⁺¹ for every natural n.
  [First summation at fixed gcd](Masullo/QRH/MeanSquare/General/KummerSummation.lean) ·
  [Analytic inputs](Masullo/QRH/MeanSquare/General/MellinSummation.lean) ·
  [Truncation](Masullo/QRH/MeanSquare/General/SquareTruncation.lean)
* For any nonzero modulus, Lean constructs the totally positive prime parameters after
  enlarging S. The construction uses ordinary ideal classes and the finitely many
  attained real sign patterns. [Prime parameters](Masullo/QRH/MeanSquare/General/PrimeParameters.lean)
* For each coprime equal-profile pair, `kummerPairExpansion` expands the kernel of [(9)](docs/gl-sieve/report.md#eq-9 "Report, §4")
  into its two integrals and five signed divisor sums, with an explicit bound for all
  truncation tails. The row blocks use the half-open intervals [2ʲ, 2ʲ⁺¹).
  The difference of the actual integrals gives the bracket in [(14)](docs/gl-sieve/report.md#eq-14 "Report, §5"). Lean bounds its
  signed remainder with multiplicity τ(g)² max τ(b).
  [Pair expansion](Masullo/QRH/MeanSquare/General/PairExpansion.lean) ·
  [Row cutoffs](Masullo/QRH/MeanSquare/General/RowBlocks.lean) ·
  [Integral identity](Masullo/QRH/MeanSquare/General/HeadMain.lean) ·
  [Signed bound](Masullo/QRH/MeanSquare/General/MainBound.lean)
* `kummerInitialExponent` proves the initial exponent 2 using [(7)](docs/gl-sieve/report.md#eq-7 "Report, §4") and the conductor
  inputs. `kummerPropositionFiveTwo` proves [(15)](docs/gl-sieve/report.md#eq-15 "Report, §5") throughout the window [(10)](docs/gl-sieve/report.md#eq-10 "Report, §4").
  Above the tail threshold, [(13)](docs/gl-sieve/report.md#eq-13 "Report, §5") bounds the signed integral remainder and all five
  errors. At bounded R, the primal sum suffices. The small-column and small-cutoff
  estimates cover P < 1 and K < 1.
  [Initial exponent](Masullo/QRH/MeanSquare/General/Initial.lean) ·
  [Expansion of (9)](Masullo/QRH/MeanSquare/General/GcdExpansion.lean) ·
  [Error bounds](Masullo/QRH/MeanSquare/General/ErrorTotal.lean) ·
  [Proposition 5.2](Masullo/QRH/MeanSquare/General/PropositionFiveTwo.lean)
* `kummerTheoremFourThree` proves [(16)](docs/gl-sieve/report.md#eq-16 "Report, §5") by summing [(15)](docs/gl-sieve/report.md#eq-15 "Report, §5") over gcds and local classes.
  Row enlargement and the
  exponent iteration give [(1)](docs/gl-sieve/report.md#eq-1 "Report, §1") for the comparison family, to which
  `familySieve_acrossModuli` applies.
  [Gcd sums](Masullo/QRH/MeanSquare/General/GcdBound.lean) ·
  [Improvement step](Masullo/QRH/MeanSquare/General/FromProposition.lean) ·
  [Iteration](Masullo/QRH/MeanSquare/General/Iteration.lean)

## Half-powers of even-order families

Goldmakher and Louvel’s Remark 3 and Corollary 1.2 fail for a single fixed
family over ℚ(i). A quadratic Kummer family satisfies Definition 1 at order
four, and every primitive square is principal. On two disjoint intervals of
prime ideals the pointwise squares also give a matrix of ones. At ε = 1/4
the proposed inequality fails for every constant. At modulus (16), twisting
a quadratic residue family by the quartic Artin character of ℚ(ζ₁₆)/ℚ(i) gives every column exact order
four and the same nontrivial primitive square. These constructions use the
named arithmetic inputs in CREDITS.
[Prime-row lower bound, §2, (C2)](docs/gl-sieve/cor12.md#eq-c2) ·
[Gaussian counterexample](Masullo/QRH/MeanSquare/HalfPowerCounterexample.lean) ·
[Quartic twist](Masullo/QRH/MeanSquare/GaussianQuarticTwist.lean)

Let n = 2h and take coprime starred indices a and b of the same colour. Their
primitive half-power quotient has conductor ab exactly when the inertia order of
the original quotient has the full 2-part of n at every prime dividing ab. To get the sieve it
suffices to test the inertia of each recurrent prime column at its own prime.
Under this weaker test, `HalfPower.correctedCorollary` gives the quadratic
large-sieve bound for primitive half-powers only. One C works for all target
families, and L counts the powered sign rows on the recurrent colours.
Under the quotient test, the powered characters
satisfy quadratic Definition 1 when reciprocity also holds at entries restored
by primitive induction.
[Quotient test, §1, (P)](docs/gl-sieve/local-axiom.md#eq-p) ·
[Half-power bound, §3, (H3)](docs/gl-sieve/local-axiom.md#eq-h3) ·
[Quotient conductor](Masullo/QRH/MeanSquare/HalfPowerLocal.lean) ·
[Recurrent-prime sieve](Masullo/QRH/MeanSquare/HalfPowerSieve.lean)

For the BGL power residue symbols over a totally imaginary field containing
μₙ, `Residue.quadraticFamily` derives the quadratic family from the symbol
and ray-class inputs. The bound in `Residue.residueSieve` also assumes the
quadratic Hecke and square-weight summation formulas, the Kummer tame conductor
formula, ray realisation and reciprocity for the comparison family, primes in
short intervals, finiteness of the quadratic twists, and unramified twist
evaluation. For this family, `Residue.primitive_eq_pointwise` gives equality
on every starred row, so `Residue.residueSieve` also bounds the pointwise
half-powers with the same C and L. Here L is at most the ray class number.
[BGL conductor, §4, (H4)](docs/gl-sieve/local-axiom.md#eq-h4) ·
[Residue symbols](Masullo/QRH/MeanSquare/ResidueHalfPower.lean) ·
[Inputs and sources](CREDITS.md#even-order-hecke-families)

## What is missing

An unconditional argument that the trace at some width `a < 1/2` is Weil's functional. By the third
result this is equivalent to excluding the zeros at distance at least `a`, so it cannot come from
rearranging what is here. The operator theory used accepts any exponents in the strip and therefore
cannot supply it; an arithmetic input is needed. Above width 5/12 that input is reduced to the
printed results listed above. No zero-free half-plane `re s > θ` with `θ < 1` is proved
unconditionally here, and this route does not reach the trace identity at widths `0 < a ≤ 5/12`.

Elsewhere, OpenAI's Lean formalisation of their Quasi-Riemann Hypothesis proves without hypotheses
that `ζ(s) ≠ 0` for `re s > 7/8` (`OAI.riemannZeta_ne_zero_of_seven_eighths_lt_re` in
`lean/OAI/NumberTheory/DirichletL/Nonvanishing.lean` of
[openai/math](https://github.com/openai/math), revision `adc7f12`; Apache-2.0; not built here).
With `θ = 7/8` in `trace_eq_efFunctional_of_ne_zero` (`Masullo/Window.lean`) it would give the
trace identity at every width `a > 3/8`. It is not imported: this library aims at a compact CC0
route, and that formalisation is about 490,000 lines.

## Status

- All results are proved without `sorry` or added axioms; the two libraries depend on `propext`,
  `Classical.choice` and `Quot.sound` only. The theorems take the external inputs above
  as hypotheses.
- The build uses a release candidate, Lean v4.37.0-rc1, sets `allowNonModules = true` in
  `lakefile.toml`, and disables `backward.isDefEq.respectTransparency` for three declarations
  (`Masullo/QRH/IdealMoebius.lean:214` and `:302`,
  `Masullo/QRH/MeanSquare/ReflectionDecay.lean:293`).
- The Lean code was written by AI models (Claude and Codex) under human direction. Models also
  reviewed the source at several stages; not every later change was reviewed again. No human expert
  has reviewed it, and no independent kernel checker has been run.
- Attributions to the literature are mostly from memory. See [CREDITS.md](CREDITS.md).
- No claim of novelty is made.

Corrections, above all from readers who know the work of Connes and Meyer, are welcome.

## Building

Install [elan](https://github.com/leanprover/elan), then run in this directory:

```sh
lake exe cache get
lake build
```

The only direct dependency is Mathlib, pinned in `lake-manifest.json`. The first command downloads
its compiled files.

## Licence

CC0 1.0; see [LICENSE.md](LICENSE.md).
