import Masullo.QRH.MeanSquare.General.GcdBound
import Masullo.QRH.MeanSquare.FamilySieveTransfer
import Masullo.QRH.MeanSquare.SieveTransposed

/-! # Deduction of [(16)](../../../../docs/gl-sieve/report.md#eq-16 "Report, §5") and the full sieve from the fixed-gcd estimate [(15)](../../../../docs/gl-sieve/report.md#eq-15 "Report, §5") -/

noncomputable section
open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum
open scoped SchwartzMap

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S
local notation "β" => fun a b => goodIdealCharacter x B π b a

/-- The fixed-gcd estimate [(15)](../../../../docs/gl-sieve/report.md#eq-15 "Report, §5"), proved in `kummerPropositionFiveTwo`.
The energy uses the coefficients of the original shell divided by the gcd. -/
def PropositionFiveTwo (α : ℝ) (W : ℝ → ℂ) : Prop :=
  ∀ ν ρ : ℝ, 0 < ν → 0 < ρ → ∃ C ≥ (0 : ℝ), ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N →
    0 < K → N^2/M*(M*N)^ν ≤ K → K ≤ M → ∀ g ∈ shellDivisors s₀ N,
    ∀ (u : KummerProfiles S) (z : 𝓘 → ℂ),
    let P := N / (absNorm g : ℝ)
    let w := reducedCoeff s₀ N (kummerProfile x S) g u z
    ‖fixedGcdSum x B π S W M N K g u z‖ ≤
      C*(2*M*N)^ρ*(M+P+√M*K^(α-1/2)+P*√(M/K))*(∑ b ∈ shell s₀ P, ‖w b‖^2)

/-- Summation of [(15)](../../../../docs/gl-sieve/report.md#eq-15 "Report, §5") and the choice of K in §5 give [(16)](../../../../docs/gl-sieve/report.md#eq-16 "Report, §5"). -/
theorem fourThree_of_propositionFiveTwo (ht : KummerTameConductor S x B.local)
    {W : 𝓢(ℝ,ℂ)} (hW : IsSieveWeight W) {α : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hE : ShellExponent s₀ β α) (localEst : PropositionFiveTwo x B π S α W) :
    TheoremFourThree s₀ β α := by
  intro ε hε
  set ν := ε/4 with hν
  have hν0 : 0 < ν := by positivity
  obtain ⟨C₁,hC₁,hb₁⟩ := hE ν hν0
  obtain ⟨C₂,hC₂,hb₂⟩ := localEst ν ν hν0 hν0
  obtain ⟨D,hD,hdiv⟩ := card_idealDivisors_le (k := k) hν0
  let q : ℝ := Nat.card (KummerProfiles S)
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  refine ⟨C₁ + 2*2^ν*q*C₂*(D*2^ν),by positivity,?_⟩
  intro M N hM hN
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hR1 : 1 ≤ M * N := one_le_mul_of_one_le_of_one_le hM hN
  have hR0 : 0 < M * N := by positivity
  have hRpow {a b : ℝ} (hab : a ≤ b) : (M * N) ^ a ≤ (M * N) ^ b :=
    Real.rpow_le_rpow_of_exponent_le hR1 hab
  have hRν1 : 1 ≤ (M * N) ^ ν := Real.one_le_rpow hR1 hν0.le
  have hR2ν1 : 1 ≤ (M * N) ^ (2 * ν) := Real.one_le_rpow hR1 (by linarith)
  set T := N ^ (2 * α - 1) * M ^ (1 - α) with hT
  have hT0 : 0 ≤ T := by positivity
  have hS : 0 ≤ M + N + T := by positivity
  by_cases hcase : M < N * (M * N) ^ ν
  · -- `(E_α)` directly.
    have hid : N ^ α = T * (M / N) ^ (α - 1) := by
      have hNp : 0 < N ^ (α - 1) := by positivity
      have e1 : M ^ (1 - α) * M ^ (α - 1) = 1 := by
        rw [← Real.rpow_add hM0]; simp
      have e2 : N ^ (2 * α - 1) = N ^ α * N ^ (α - 1) := by
        rw [← Real.rpow_add hN0]; ring_nf
      rw [Real.div_rpow hM0.le hN0.le, hT, e2]
      calc N ^ α = N ^ α * (M ^ (1 - α) * M ^ (α - 1)) * (N ^ (α - 1) / N ^ (α - 1)) := by
            rw [e1, div_self hNp.ne']; ring
        _ = _ := by ring
    have hNα : N ^ α ≤ T * (M * N) ^ ν := by
      rw [hid]
      gcongr
      calc (M / N) ^ (α - 1) ≤ ((M * N) ^ ν) ^ (α - 1) :=
            Real.rpow_le_rpow (by positivity)
              ((div_le_iff₀ hN0).mpr (by linarith [mul_comm ((M * N) ^ ν) N])) (by linarith)
        _ = (M * N) ^ (ν * (α - 1)) := (Real.rpow_mul hR0.le _ _).symm
        _ ≤ (M * N) ^ ν := hRpow (by nlinarith)
    refine (hb₁ M N hM hN).mono ?_
    calc C₁ * (M * N) ^ ν * (M + N ^ α)
        ≤ C₁ * (M * N) ^ ν * ((M * N) ^ ν * (M + N + T)) := by
          gcongr
          nlinarith [mul_le_mul_of_nonneg_right hRν1 (by linarith : 0 ≤ M + N)]
      _ = C₁ * (M * N) ^ (2 * ν) * (M + N + T) := by
          rw [two_mul, Real.rpow_add hR0]; ring
      _ ≤ (C₁ + 2 * 2 ^ ν * q * C₂ * (D*2^ν)) * (M * N) ^ ε * (M + N + T) := by
          gcongr
          · exact le_add_of_nonneg_right (by positivity)
          · linarith
  · -- The local estimate at `K = N² R^ν / M`.
    push Not at hcase
    set K := N ^ 2 * (M * N) ^ ν / M with hK
    have hK0 : 0 < K := by positivity
    have hKlo : N ^ 2 / M * (M * N) ^ ν ≤ K := le_of_eq (by rw [hK]; ring)
    have hKhi : K ≤ M * (M * N) ^ (-ν) := by
      rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, hK,
        div_le_div_iff₀ hM0 (by positivity)]
      have h0 : 0 ≤ N * (M * N) ^ ν := by positivity
      nlinarith [mul_self_le_mul_self h0 hcase]
    have hKM : K ≤ M := hKhi.trans (mul_le_of_le_one_right hM0.le
      (Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)))
    set E := M + N + √M * K ^ (α - 1 / 2) + N * √(M / K) with hE
    have h1 : √M * K ^ (α - 1 / 2) = T * (M * N) ^ (ν * (α - 1 / 2)) := by
      have eM : M ^ (1 / 2 : ℝ) / M ^ (α - 1 / 2) = M ^ (1 - α) := by
        rw [← Real.rpow_sub hM0]; congr 1; ring
      have eN : (N ^ 2) ^ (α - 1 / 2) = N ^ (2 * α - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
      rw [Real.sqrt_eq_rpow, hK, Real.div_rpow (by positivity) hM0.le,
        Real.mul_rpow (by positivity) (by positivity), eN, ← Real.rpow_mul hR0.le, hT, ← eM]
      ring
    have h2 : N * √(M / K) ≤ M := by
      have hsq : N ^ 2 * (M / K) = M ^ 2 / (M * N) ^ ν := by
        rw [hK]; field_simp
      rw [← Real.sqrt_sq hN0.le, ← Real.sqrt_mul (sq_nonneg _), hsq]
      calc √(M ^ 2 / (M * N) ^ ν) ≤ √(M ^ 2) :=
            Real.sqrt_le_sqrt (div_le_self (sq_nonneg _) hRν1)
        _ = M := Real.sqrt_sq hM0.le
    have hEle : E ≤ 2 * (M * N) ^ (2 * ν) * (M + N + T) := by
      have h3 : T * (M * N) ^ (ν * (α - 1 / 2)) ≤ T * (M * N) ^ (2 * ν) :=
        mul_le_mul_of_nonneg_left (hRpow (by nlinarith)) hT0
      rw [hE, h1]
      nlinarith [mul_le_mul_of_nonneg_right hR2ν1 (by linarith : 0 ≤ M + N)]
    have hE0 : 0 ≤ E := by rw [hE]; positivity
    have hT (b : 𝓘) (hb : b ∈ shell s₀ N) : ((idealDivisors b).card : ℝ) ≤ D*2^ν*N^ν := by
      obtain ⟨-,hn,hs,-⟩ := (mem_shell hN0.le).mp hb
      calc _ ≤ D*(absNorm b : ℝ)^ν := hdiv _ hs.ne_zero
           _ ≤ D*(2*N)^ν := by gcongr
           _ = _ := by rw [Real.mul_rpow (by norm_num) hN0.le]; ring
    have hbound := sieveBound_of_fixedGcd x B π S ht hW hM0 hN0.le hKM
      (show 0 ≤ C₂*(2*M*N)^ν*E by positivity) hT
    refine (hbound (fun g hg u z => ?_)).mono ?_
    · have hgn : g ≠ 0 := by
        obtain ⟨a,ha,hg⟩ := mem_biUnion.mp hg
        have h := ((mem_shell hN0.le).mp ha).2.2.1.ne_zero
        exact ne_zero_of_dvd_ne_zero h ((mem_idealDivisors h).mp hg)
      have hP : N/(absNorm g : ℝ) ≤ N := div_le_self hN0.le
        (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr hgn))
      refine (hb₂ M N K hM hN hK0 hKlo hKM g hg u z).trans ?_
      dsimp only [E]
      gcongr
    · change q * (C₂ * (2*M*N)^ν * E) * (D*2^ν*N^ν) ≤ _
      have hNν : N^ν ≤ (M*N)^ν := Real.rpow_le_rpow hN0.le (le_mul_of_one_le_left hN0.le hM) hν0.le
      rw [mul_assoc 2 M N,Real.mul_rpow (by norm_num) hR0.le]
      calc _ ≤ q*(C₂*(2^ν*(M*N)^ν)*(2*(M*N)^(2*ν)*(M+N+T)))*(D*2^ν*(M*N)^ν) := by gcongr
           _ = (2*2^ν*q*C₂*(D*2^ν))*((M*N)^ν*(M*N)^(2*ν)*(M*N)^ν)*(M+N+T) := by ring
           _ ≤ _ := by
             rw [← Real.rpow_add hR0, ← Real.rpow_add hR0, show ν+2*ν+ν = ε by linarith]
             gcongr
             exact le_add_of_nonneg_left hC₁

/-- Once [(15)](../../../../docs/gl-sieve/report.md#eq-15 "Report, §5") is available in the improvement step, the iteration gives [(1)](../../../../docs/gl-sieve/report.md#eq-1 "Report, §1")
for the primitive Kummer comparison. -/
theorem kummerSieve_of_propositionFiveTwo {W : 𝓢(ℝ,ℂ)} (hW : IsSieveWeight W) {H : ℝ → ℂ}
    (fe : QuadraticHeckeSummation k W H) (ht : KummerTameConductor S x B.local)
    (ray : KummerRayRealisation x B π S) (primes : ShortIntervalPrimes s₀)
    (step : ∀ α : ℝ, 1 < α → α ≤ 2 → ShellExponent s₀ β α → PropositionFiveTwo x B π S α W) :
    Comparison.FamilySieve s₀ (kummerIdealCharacter x B π) := by
  have h2 := kummerInitialExponent x B π S hW fe ht ray
  have improve (α : ℝ) (hα : 1 < α) (hα₂ : α ≤ 2) (hE : ShellExponent s₀ β α) :=
    shellExponent_step hα hα₂ (fourThree_of_propositionFiveTwo x B π S ht hW hα hα₂ hE (step α hα hα₂ hE))
      (kummerRowEnlargement x B π primes)
  intro ε hε
  obtain ⟨C,hC,h⟩ := sieve_of_shellExponent (goodIdealCharacter_entries x B π s₀).norm_le
    (fun _ hα => shellExponent_of_iteration h2 improve hα) ε hε
  refine ⟨C,hC,fun M N hM hN => (h M N hM hN).congr ?_⟩
  intro a ha b hb
  obtain ⟨-,hs,hg⟩ := (mem_cutoff (zero_le_one.trans hN)).mp hb
  exact (kummerIdealCharacter_eq_good x B π S ht hs hg
    (Or.inl ((mem_cutoff (zero_le_one.trans hM)).mp ha).2.2)).symm

/-- Reduction for any target modulus and any Definition 1 family to [(15)](../../../../docs/gl-sieve/report.md#eq-15 "Report, §5") for
one Kummer comparison. The transfer constant depends on the target family. -/
theorem familySieve_of_propositionFiveTwo {W : 𝓢(ℝ,ℂ)} (hW : IsSieveWeight W) {H : ℝ → ℂ}
    (fe : QuadraticHeckeSummation k W H) (ht : KummerTameConductor S x B.local)
    (ray : KummerRayRealisation x B π S) (primes : ShortIntervalPrimes s₀)
    (recip : KummerReciprocity x B π S) (tame : Comparison.SquarefreeConductorQuotients k)
    (eval : Comparison.UnramifiedTwistEvaluation k) {c : 𝓘} (hc : c ≠ 0)
    {χ : 𝓘 → 𝓘 →*₀ ℂ} {f : 𝓘 → 𝓘} (family : IsQuadraticHeckeFamily c χ f)
    (step : ∀ α : ℝ, 1 < α → α ≤ 2 → ShellExponent s₀ β α → PropositionFiveTwo x B π S α W) :
    Comparison.FamilySieve c χ :=
  Comparison.familySieve_acrossModuli tame eval hc (squarefree_badRadical S).ne_zero family
    (kummerDefinitionOne x B π S ht recip ray) (kummerSieve_of_propositionFiveTwo x B π S hW fe ht ray primes step)

end Masullo.QRH.MeanSquare.General
