import Masullo.QRH.MeanSquare.General.PropositionFiveTwo
import Masullo.QRH.MeanSquare.General.PrimeParameters
import Masullo.QRH.MeanSquare.FamilyTwistSieve

/-! # The quadratic large sieve for quadratic Hecke families over a number field -/

noncomputable section
open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum
open scoped SchwartzMap

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
local notation "𝓟" => HeightOneSpectrum (𝓞 k)

variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S

/-- Equation [(16)](../../../../docs/gl-sieve/report.md#eq-16 "Report, §5") for the Kummer comparison at every input shell exponent
between 1 and 2. The sums over gcds and profiles are taken before the supremum
over coefficients. -/
theorem kummerTheoremFourThree {W : 𝓢(ℝ,ℂ)} (hW : IsSieveWeight W) {H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (fe : QuadraticHeckeSummation k W H) (summ : SquareWeightSummation k W H J)
    (ht : KummerTameConductor S x B.local) (ray : KummerRayRealisation x B π S)
    (recip : KummerReciprocity x B π S) {α : ℝ} (hα : 1 < α) (hα₂ : α ≤ 2)
    (hE : ShellExponent s₀ (fun a b => goodIdealCharacter x B π b a) α) :
    TheoremFourThree s₀ (fun a b => goodIdealCharacter x B π b a) α :=
  fourThree_of_propositionFiveTwo x B π S ht hW hα hα₂ hE
    (kummerPropositionFiveTwo x B π S hW fe summ ht ray recip hα.le hE)

/-- Inequality [(1)](../../../../docs/gl-sieve/report.md#eq-1 "Report, §1") for the primitive Kummer comparison, with both cutoffs real.
The improvement step in the iteration is the proved fixed-gcd estimate [(15)](../../../../docs/gl-sieve/report.md#eq-15 "Report, §5"). -/
theorem kummerFamilySieve {W : 𝓢(ℝ,ℂ)} (hW : IsSieveWeight W) {H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (fe : QuadraticHeckeSummation k W H) (summ : SquareWeightSummation k W H J)
    (ht : KummerTameConductor S x B.local) (ray : KummerRayRealisation x B π S)
    (recip : KummerReciprocity x B π S) (primes : ShortIntervalPrimes s₀) :
    Comparison.FamilySieve s₀ (kummerIdealCharacter x B π) :=
  kummerSieve_of_propositionFiveTwo x B π S hW fe ht ray primes fun _ hα _ hE =>
    kummerPropositionFiveTwo x B π S hW fe summ ht ray recip hα.le hE

def comparisonBadPlaces {c : 𝓘} (hc : c ≠ 0) : Finset 𝓟 :=
  (exists_primeParameters hc).choose

def comparisonPrimeParameter {c : 𝓘} (hc : c ≠ 0) : 𝓘 → kˣ :=
  (exists_primeParameters hc).choose_spec.choose

theorem comparisonPrimeParameter_spec {c : 𝓘} (hc : c ≠ 0) :
    (∀ v : 𝓟, v.asIdeal ∣ span {(2 : 𝓞 k)} * c → v ∈ comparisonBadPlaces hc) ∧
    PrimeParameters (comparisonBadPlaces hc) (comparisonPrimeParameter hc) :=
  (exists_primeParameters hc).choose_spec.choose_spec

/-- Inequality [(1)](../../../../docs/gl-sieve/report.md#eq-1 "Report, §1") for every Definition 1 family at a nonzero modulus of a number
field. The cited Kummer conductor, ray character and reciprocity results apply to
any `S` and `x` satisfying the two conditions in `comparisonPrimeParameter_spec hc`.
In this application `B` gives the local Hilbert symbols, and `π v` is a uniformiser
of the completion at each finite place `v`.
For every `W` satisfying `IsSieveWeight W`, the archimedean appendix constructs kernels
`H` and `J` satisfying both summation hypotheses in [(A2)](../../../../docs/gl-sieve/archimedean.md#eq-a2 "Archimedean, §1") and [(A3)](../../../../docs/gl-sieve/archimedean.md#eq-a3 "Archimedean, §1")–[(A6)](../../../../docs/gl-sieve/archimedean.md#eq-a6 "Archimedean, §1"). This applies to the weight chosen here.
It suffices that there exist `B`, `π`, `H` and `J` satisfying the hypotheses together,
since the conclusion `Comparison.FamilySieve c χ` is independent of all four.
The constant can depend on the family. The two ray class hypotheses occur only
in transferring the comparison estimate across moduli. -/
theorem numberFieldFamilySieve {c : 𝓘} (hc : c ≠ 0)
    {χ : 𝓘 → 𝓘 →*₀ ℂ} {f : 𝓘 → 𝓘} (family : IsQuadraticHeckeFamily c χ f)
    {H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (fe : QuadraticHeckeSummation k exists_sieveWeight.choose H)
    (summ : SquareWeightSummation k exists_sieveWeight.choose H J)
    (ht : KummerTameConductor (comparisonBadPlaces hc) (comparisonPrimeParameter hc) B.local)
    (ray : KummerRayRealisation (comparisonPrimeParameter hc) B π (comparisonBadPlaces hc))
    (recip : KummerReciprocity (comparisonPrimeParameter hc) B π (comparisonBadPlaces hc))
    (primes : ShortIntervalPrimes (badRadical (comparisonBadPlaces hc)))
    (tame : Comparison.SquarefreeConductorQuotients k) (eval : Comparison.UnramifiedTwistEvaluation k) :
    Comparison.FamilySieve c χ :=
  Comparison.familySieve_acrossModuli tame eval hc (squarefree_badRadical _).ne_zero family
    (kummerDefinitionOne _ B π _ ht recip ray)
    (kummerFamilySieve _ B π _ exists_sieveWeight.choose_spec fe summ ht ray recip primes)

/-- The linear sieve for primitive quadratic columns with the prime support,
transpose values and finite sign rows in `RecurrentComparison`. The recurrent-prime
argument establishes these data in [§§3–4, (L3)–(L4)](../../../../docs/gl-sieve/linear.md#eq-l3). -/
theorem numberFieldFamilySieve_recurrent {c : 𝓘} (hc : c ≠ 0)
    {H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (fe : QuadraticHeckeSummation k exists_sieveWeight.choose H)
    (summ : SquareWeightSummation k exists_sieveWeight.choose H J)
    (ht : KummerTameConductor (comparisonBadPlaces hc) (comparisonPrimeParameter hc) B.local)
    (ray : KummerRayRealisation (comparisonPrimeParameter hc) B π (comparisonBadPlaces hc))
    (recip : KummerReciprocity (comparisonPrimeParameter hc) B π (comparisonBadPlaces hc))
    (primes : ShortIntervalPrimes (badRadical (comparisonBadPlaces hc)))
    (twists : Comparison.FiniteQuadraticTwists (c * badRadical (comparisonBadPlaces hc)))
    (eval : Comparison.UnramifiedTwistEvaluation k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ (χ : 𝓘 → 𝓘 →*₀ ℂ) (f : 𝓘 → 𝓘), Comparison.RecurrentComparison c χ f →
      ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
        SieveBound (sieveIdeals c M) (sieveIdeals c N) (fun a b => χ b a)
          (C * Comparison.signRowCount c χ * (M*N)^ε * (M+N)) := by
  apply Comparison.familySieve_recurrent hc (squarefree_badRadical _).ne_zero twists eval
    (kummerDefinitionOne _ B π _ ht recip ray) _ _
    (kummerFamilySieve _ B π _ exists_sieveWeight.choose_spec fe summ ht ray recip primes) hε
  · intro t htg p hp hps hpt
    rw [kummerIdealCharacter_eq_good _ B π _ ht htg.1 htg.2 (Or.inl hps)]
    intro hz
    have he := (goodIdealCharacter_prime (comparisonPrimeParameter hc) B π hp).2 hpt
    simp [hz] at he
  · intro r v a hg ha
    rw [kummerIdealCharacter_eq_good _ B π _ ht hg.1 hg.2 (Or.inl ha),
      kummerIdealCharacter_eq_good _ B π _ ht hg.1.of_mul_left hg.2.of_mul_left_left (Or.inl ha),
      kummerIdealCharacter_eq_good _ B π _ ht hg.1.of_mul_right hg.2.of_mul_left_right (Or.inl ha)]
    exact goodIdealCharacter_index_mul _ B π hg.1.of_mul_left.ne_zero hg.1.of_mul_right.ne_zero _

/-- The sieve under the two recurrent-prime conditions of
[§1, (1)](../../../../docs/gl-sieve/report.md#eq-1). The constant is uniform in
the colouring, its reciprocity signs and the primitive quadratic columns.
`Comparison.NarrowFamily.signRowCount_eq` identifies the displayed count with
the number of distinct rows on recurrent colours. -/
theorem numberFieldFamilySieve_narrow {c : 𝓘} (hc : c ≠ 0)
    {H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (fe : QuadraticHeckeSummation k exists_sieveWeight.choose H)
    (summ : SquareWeightSummation k exists_sieveWeight.choose H J)
    (ht : KummerTameConductor (comparisonBadPlaces hc) (comparisonPrimeParameter hc) B.local)
    (ray : KummerRayRealisation (comparisonPrimeParameter hc) B π (comparisonBadPlaces hc))
    (recip : KummerReciprocity (comparisonPrimeParameter hc) B π (comparisonBadPlaces hc))
    (primes : ShortIntervalPrimes (badRadical (comparisonBadPlaces hc)))
    (twists : Comparison.FiniteQuadraticTwists (c * badRadical (comparisonBadPlaces hc)))
    (eval : Comparison.UnramifiedTwistEvaluation k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ (χ : 𝓘 → 𝓘 →*₀ ℂ) (f : 𝓘 → 𝓘) {G : Type} [Finite G]
      (cl : 𝓘 → G) (sign : G → G → ℂ), Comparison.NarrowFamily c χ f cl sign →
      ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
        SieveBound (sieveIdeals c M) (sieveIdeals c N) (fun a b => χ b a)
          (C * Comparison.signRowCount c χ * (M*N)^ε * (M+N)) := by
  obtain ⟨C, hC, bound⟩ := numberFieldFamilySieve_recurrent B π hc fe summ ht ray recip primes twists eval hε
  exact ⟨C, hC, fun χ f _ _ _ _ h => bound χ f (h.recurrentComparison eval hc)⟩

/-- One constant for all Definition 1 families over the given field and modulus,
after multiplication by the number of distinct sign rows on recurrent colours,
as in [§1, (L1)–(L2)](../../../../docs/gl-sieve/linear.md#eq-l1).
The Kummer parameters, local Hilbert symbols and uniformisers are fixed before
the target family and its reciprocity law. -/
theorem numberFieldFamilySieve_linear {c : 𝓘} (hc : c ≠ 0)
    {H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (fe : QuadraticHeckeSummation k exists_sieveWeight.choose H)
    (summ : SquareWeightSummation k exists_sieveWeight.choose H J)
    (ht : KummerTameConductor (comparisonBadPlaces hc) (comparisonPrimeParameter hc) B.local)
    (ray : KummerRayRealisation (comparisonPrimeParameter hc) B π (comparisonBadPlaces hc))
    (recip : KummerReciprocity (comparisonPrimeParameter hc) B π (comparisonBadPlaces hc))
    (primes : ShortIntervalPrimes (badRadical (comparisonBadPlaces hc)))
    (twists : Comparison.FiniteQuadraticTwists (c * badRadical (comparisonBadPlaces hc)))
    (eval : Comparison.UnramifiedTwistEvaluation k) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ (χ : 𝓘 → 𝓘 →*₀ ℂ) (f : 𝓘 → 𝓘), IsQuadraticHeckeFamily c χ f →
      ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
        SieveBound (sieveIdeals c M) (sieveIdeals c N) (fun a b => χ b a)
          (C * Comparison.signRowCount c χ * (M*N)^ε * (M+N)) := by
  obtain ⟨C, hC, bound⟩ := numberFieldFamilySieve_narrow B π hc fe summ ht ray recip primes twists eval hε
  refine ⟨C, hC, fun χ f family => ?_⟩
  obtain ⟨G, _, cl, sign, h⟩ := Comparison.narrowFamily_of_quadratic family
  exact bound χ f cl sign h

end Masullo.QRH.MeanSquare.General
