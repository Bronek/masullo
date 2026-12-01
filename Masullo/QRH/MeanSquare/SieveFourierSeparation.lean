import Masullo.QRH.MeanSquare.SieveWeight
import Masullo.QRH.MeanSquare.KernelSeparation
import Masullo.QRH.MeanSquare.DualKernel

/-!
# Fourier separation of the transformed kernel `E₃`

In the middle dual error `E₃` of [§4, (12a)](../../../docs/gl-sieve/report.md#eq-12a), the transformed
weight `𝒯f(C · n(b) n(c))` couples the two columns. With `x = n(b)/P` and `x' = n(c)/P` in
`[1, 2]`, the kernel is `ψ(-(log x + log x'))` for the cut dual kernel `ψ = cutDualKernel f χ a`
at the shift `a = (log C)/2`, where `χ` is a fixed cut equal to one on `[-log 4, 0]`. The `L¹`
norms of `ψ` and `ψ''` are bounded uniformly in the shift (`exists_cutDualKernel_bounds`), so
Fourier inversion writes the kernel as `∫ 𝓕ψ(t) x^{-2πit} x'^{-2πit} dt` with
`|𝓕ψ(t)| ≤ A (1 + t²)⁻¹` uniformly in `C`. See [§2 of the archimedean estimates](../../../docs/gl-sieve/archimedean.md#fixed-gcd) for the signature-dependent bound.

`exists_sqTransform_separated` bounds a family of such bilinear forms by mean squares of the
separated linear forms with phases `x^{iτ}`, uniformly in the scales `C ρ > 0`.
-/

noncomputable section

open MeasureTheory Set
open scoped SchwartzMap FourierTransform ContDiff Real

namespace Masullo.QRH.MeanSquare

/-- A cut equal to one on `[-log 4, 0]`. -/
def sepCutoff : ContDiffBump (-Real.log 2) :=
  ⟨Real.log 2, Real.log 2 + 1, Real.log_pos one_lt_two, by linarith⟩

/-- The cut `sepCutoff` with complex values. -/
def sepChi (s : ℝ) : ℂ := (sepCutoff s : ℂ)

lemma contDiff_sepChi : ContDiff ℝ ∞ sepChi :=
  Complex.ofRealCLM.contDiff.comp sepCutoff.contDiff

lemma hasCompactSupport_sepChi : HasCompactSupport sepChi :=
  sepCutoff.hasCompactSupport.comp_left Complex.ofReal_zero

private lemma sqrt_eq_exp' {y : ℝ} (hy : 0 < y) : √y = Real.exp (Real.log y / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  ring_nf

/-- On `[1, 2]²` the transformed weight is a cut dual kernel at the shift `(log C)/2`. -/
lemma sqTransform_eq_cutDualKernel (f : 𝓢(ℝ, ℂ)) {C x₁ x₂ : ℝ} (hC : 0 < C)
    (h₁ : 1 ≤ x₁ ∧ x₁ ≤ 2) (h₂ : 1 ≤ x₂ ∧ x₂ ≤ 2) :
    sqTransform f (C * (x₁ * x₂)) =
      cutDualKernel f sepChi (Real.log C / 2) (-(Real.log x₁ + Real.log x₂)) := by
  have hx₁ : 0 < x₁ := by linarith
  have hx₂ : 0 < x₂ := by linarith
  have l₁ := Real.log_nonneg h₁.1
  have l₁' := Real.log_le_log hx₁ h₁.2
  have l₂ := Real.log_nonneg h₂.1
  have l₂' := Real.log_le_log hx₂ h₂.2
  have hχ : sepChi (-(Real.log x₁ + Real.log x₂)) = 1 := by
    rw [sepChi, sepCutoff.one_of_mem_closedBall, Complex.ofReal_one]
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    change -Real.log 2 ≤ _ ∧ _ ≤ Real.log 2
    constructor <;> linarith
  rw [cutDualKernel, hχ, one_mul, logDualKernel, sqTransform, sqrt_eq_exp' (by positivity),
    Real.log_mul hC.ne' (by positivity), Real.log_mul hx₁.ne' hx₂.ne']
  congr 2
  ring

lemma continuous_logCharacter_left (x : ℝ) : Continuous fun τ : ℝ => logCharacter τ x := by
  unfold logCharacter
  fun_prop

/-- Separation of a family of bilinear forms with kernel `𝒯f(C ρ · x x')`, `x, x' ∈ [1, 2]`,
uniformly in the scales `C ρ > 0`: the bound is `A` times any common bound for the mean
squares of the separated linear forms twisted by `x^{iτ}`. -/
theorem exists_sqTransform_separated (f : 𝓢(ℝ, ℂ)) : ∃ A ≥ (0 : ℝ),
    ∀ {R N₁ N₂ : Type} (rows : Finset R) (cols₁ : Finset N₁) (cols₂ : Finset N₂)
      (c₁ : R → N₁ → ℂ) (c₂ : R → N₂ → ℂ) (x₁ : N₁ → ℝ) (x₂ : N₂ → ℝ) (C : R → ℝ) {Bd : ℝ},
      (∀ n ∈ cols₁, 1 ≤ x₁ n ∧ x₁ n ≤ 2) → (∀ n ∈ cols₂, 1 ≤ x₂ n ∧ x₂ n ≤ 2) →
      (∀ ρ ∈ rows, 0 < C ρ) →
      (∀ τ, ∑ ρ ∈ rows, ‖∑ n ∈ cols₁, c₁ ρ n * logCharacter τ (x₁ n)‖ ^ 2 ≤ Bd) →
      (∀ τ, ∑ ρ ∈ rows, ‖∑ n ∈ cols₂, c₂ ρ n * logCharacter τ (x₂ n)‖ ^ 2 ≤ Bd) →
      ∑ ρ ∈ rows, ‖∑ n₁ ∈ cols₁, ∑ n₂ ∈ cols₂,
          c₁ ρ n₁ * c₂ ρ n₂ * sqTransform f (C ρ * (x₁ n₁ * x₂ n₂))‖ ≤ A * Bd := by
  obtain ⟨B, hB0, hB⟩ := exists_cutDualKernel_bounds f contDiff_sepChi hasCompactSupport_sepChi 2
  set A₀ : ℝ := B + ((2 * π) ^ 2)⁻¹ * B
  have hA₀ : 0 ≤ A₀ := by positivity
  set G : ℝ → ℝ := fun t => A₀ * (1 + t ^ 2)⁻¹
  have hGi : Integrable G := integrable_inv_one_add_sq.const_mul A₀
  refine ⟨∫ t, G t, integral_nonneg fun t => by positivity, ?_⟩
  intro R N₁ N₂ rows cols₁ cols₂ c₁ c₂ x₁ x₂ C Bd hx₁ hx₂ hC hS₁ hS₂
  -- the kernel of row `ρ` and its Fourier transform
  set ψ : R → ℝ → ℂ := fun ρ => cutDualKernel f sepChi (Real.log (C ρ) / 2)
  have hψ : ∀ ρ, (∀ t, ‖𝓕 (ψ ρ) t‖ ≤ G t) ∧ Integrable (𝓕 (ψ ρ)) ∧
      ∀ s, ψ ρ s = ∫ t, Complex.exp (↑(2 * π * t * s) * Complex.I) * 𝓕 (ψ ρ) t := by
    intro ρ
    have h := hB (Real.log (C ρ) / 2)
    obtain ⟨hb, hi, hinv⟩ := fourier_decay_and_inversion le_rfl
      (h.1.of_le (WithTop.coe_le_coe.mpr le_top)) fun k hk => (h.2 k hk).1
    refine ⟨fun t => (hb t).trans ?_, hi, hinv⟩
    rw [sq_abs]
    change _ ≤ (B + ((2 * π) ^ 2)⁻¹ * B) * (1 + t ^ 2)⁻¹
    gcongr
    · simpa using (h.2 0 (Nat.zero_le _)).2
    · exact (h.2 2 le_rfl).2
  set S₁ : R → ℝ → ℂ := fun ρ t => ∑ n ∈ cols₁, c₁ ρ n * logCharacter (-(2 * π * t)) (x₁ n)
  set S₂ : R → ℝ → ℂ := fun ρ t => ∑ n ∈ cols₂, c₂ ρ n * logCharacter (-(2 * π * t)) (x₂ n)
  have hcS₁ : ∀ ρ, Continuous (S₁ ρ) := fun ρ => continuous_finsetSum _ fun n _ =>
    continuous_const.mul ((continuous_logCharacter_left _).comp (by fun_prop))
  have hcS₂ : ∀ ρ, Continuous (S₂ ρ) := fun ρ => continuous_finsetSum _ fun n _ =>
    continuous_const.mul ((continuous_logCharacter_left _).comp (by fun_prop))
  have hbS₁ : ∀ ρ t, ‖S₁ ρ t‖ ≤ ∑ n ∈ cols₁, ‖c₁ ρ n‖ := fun ρ t =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
      rw [norm_mul, norm_logCharacter, mul_one])
  have hbS₂ : ∀ ρ t, ‖S₂ ρ t‖ ≤ ∑ n ∈ cols₂, ‖c₂ ρ n‖ := fun ρ t =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => by
      rw [norm_mul, norm_logCharacter, mul_one])
  -- each bilinear form is an integral
  have hrep : ∀ ρ ∈ rows, ∑ n₁ ∈ cols₁, ∑ n₂ ∈ cols₂,
      c₁ ρ n₁ * c₂ ρ n₂ * sqTransform f (C ρ * (x₁ n₁ * x₂ n₂)) =
        ∫ t, 𝓕 (ψ ρ) t * (S₁ ρ t * S₂ ρ t) := by
    intro ρ hρ
    have hterm : ∀ n₁ ∈ cols₁, ∀ n₂ ∈ cols₂, Integrable fun t =>
        c₁ ρ n₁ * c₂ ρ n₂ * (logCharacter (-(2 * π * t)) (x₁ n₁) *
          logCharacter (-(2 * π * t)) (x₂ n₂) * 𝓕 (ψ ρ) t) := by
      intro n₁ _ n₂ _
      refine Integrable.const_mul ((hψ ρ).2.1.bdd_mul (c := 1) ?_ ?_) _
      · exact (((continuous_logCharacter_left _).comp (by fun_prop)).mul
          ((continuous_logCharacter_left _).comp (by fun_prop))).aestronglyMeasurable
      · exact Filter.Eventually.of_forall fun t => by
          rw [norm_mul, norm_logCharacter, norm_logCharacter, mul_one]
    have hexp : ∀ t, 𝓕 (ψ ρ) t * (S₁ ρ t * S₂ ρ t) = ∑ n₁ ∈ cols₁, ∑ n₂ ∈ cols₂,
        c₁ ρ n₁ * c₂ ρ n₂ * (logCharacter (-(2 * π * t)) (x₁ n₁) *
          logCharacter (-(2 * π * t)) (x₂ n₂) * 𝓕 (ψ ρ) t) := by
      intro t
      simp only [S₁, S₂]
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hexp]
    rw [integral_finsetSum _ fun n₁ h₁ => integrable_finsetSum _ fun n₂ h₂ => hterm n₁ h₁ n₂ h₂]
    refine Finset.sum_congr rfl fun n₁ h₁ => ?_
    rw [integral_finsetSum _ fun n₂ h₂ => hterm n₁ h₁ n₂ h₂]
    refine Finset.sum_congr rfl fun n₂ h₂ => ?_
    rw [integral_const_mul, sqTransform_eq_cutDualKernel f (hC ρ hρ) (hx₁ n₁ h₁) (hx₂ n₂ h₂),
      show cutDualKernel f sepChi (Real.log (C ρ) / 2) = ψ ρ from rfl, (hψ ρ).2.2]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
    simp only
    rw [logCharacter_mul_logCharacter]
    congr 3
    push_cast
    ring
  -- pointwise and integrated bounds
  set H : R → ℝ → ℝ := fun ρ t => G t * ((‖S₁ ρ t‖ ^ 2 + ‖S₂ ρ t‖ ^ 2) / 2)
  have hHi : ∀ ρ, Integrable (H ρ) := by
    intro ρ
    refine (hGi.mul_const (((∑ n ∈ cols₁, ‖c₁ ρ n‖) ^ 2 + (∑ n ∈ cols₂, ‖c₂ ρ n‖) ^ 2) / 2)).mono'
      (hGi.aestronglyMeasurable.mul ((((hcS₁ ρ).norm.pow 2).add ((hcS₂ ρ).norm.pow 2)).div_const
        2).aestronglyMeasurable) (Filter.Eventually.of_forall fun t => ?_)
    have hG0 : 0 ≤ G t := by positivity
    rw [Real.norm_of_nonneg (by positivity)]
    simp only [H]
    gcongr
    · exact hbS₁ ρ t
    · exact hbS₂ ρ t
  have hle : ∀ ρ ∈ rows, ‖∫ t, 𝓕 (ψ ρ) t * (S₁ ρ t * S₂ ρ t)‖ ≤ ∫ t, H ρ t := by
    intro ρ _
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Filter.Eventually.of_forall fun _ => norm_nonneg _) (hHi ρ)
      (Filter.Eventually.of_forall fun t => ?_))
    simp only [H, norm_mul]
    have h2 : ‖S₁ ρ t‖ * ‖S₂ ρ t‖ ≤ (‖S₁ ρ t‖ ^ 2 + ‖S₂ ρ t‖ ^ 2) / 2 := by
      nlinarith [sq_nonneg (‖S₁ ρ t‖ - ‖S₂ ρ t‖)]
    exact mul_le_mul ((hψ ρ).1 t) h2 (by positivity) (by positivity)
  calc ∑ ρ ∈ rows, ‖∑ n₁ ∈ cols₁, ∑ n₂ ∈ cols₂,
          c₁ ρ n₁ * c₂ ρ n₂ * sqTransform f (C ρ * (x₁ n₁ * x₂ n₂))‖
      = ∑ ρ ∈ rows, ‖∫ t, 𝓕 (ψ ρ) t * (S₁ ρ t * S₂ ρ t)‖ :=
        Finset.sum_congr rfl fun ρ hρ => by rw [hrep ρ hρ]
    _ ≤ ∑ ρ ∈ rows, ∫ t, H ρ t := Finset.sum_le_sum hle
    _ = ∫ t, ∑ ρ ∈ rows, H ρ t := (integral_finsetSum _ fun ρ _ => hHi ρ).symm
    _ ≤ ∫ t, G t * Bd := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun t =>
          Finset.sum_nonneg fun ρ _ => by positivity) (hGi.mul_const Bd)
          (Filter.Eventually.of_forall fun t => ?_)
        simp only [H]
        rw [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_add_distrib]
        have hG0 : 0 ≤ G t := by positivity
        have := add_le_add (hS₁ (-(2 * π * t))) (hS₂ (-(2 * π * t)))
        exact mul_le_mul_of_nonneg_left (by linarith) hG0
    _ = (∫ t, G t) * Bd := integral_mul_const _ _

end Masullo.QRH.MeanSquare
