import Masullo.QRH.MeanSquare.TransferKernel

/-!
# Weights for the fixed-gcd expansion

The row weight in [§4, (7)](../../../docs/gl-sieve/report.md#eq-7) produces the two square weights in
[§1, (A3)](../../../docs/gl-sieve/archimedean.md#eq-a3). These are `directWeight W x = W(x²)` on the direct side and
`dualWeight W x = 𝒯W(x²) = gaoZhaoTransform W x` on the dual side. With
`𝒯h(v) = gaoZhaoTransform h (√v)` (`sqTransform`), the ordinary Poisson formula [(E2)](../../../docs/gl-sieve/examples.md#eq-e2) has the
zero-frequency constant `zeroMode f = gaoZhaoTransform f 0 / |𝓔ˣ|`.
-/

noncomputable section

open NumberField
open scoped SchwartzMap FourierTransform ContDiff

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

/-- The fixed row weight `W ∈ C_c^∞((1/2, 5/2))`: real, nonnegative and at least one on
`[1, 2]`. -/
def IsSieveWeight (W : 𝓢(ℝ, ℂ)) : Prop :=
  (∀ x, (W x).im = 0) ∧ (∀ x, 0 ≤ (W x).re) ∧ (∀ x, 1 ≤ x → x ≤ 2 → 1 ≤ (W x).re) ∧
    ∀ x, W x ≠ 0 → 1 / 2 < x ∧ x < 5 / 2

theorem exists_sieveWeight : ∃ W, IsSieveWeight W := by
  let b : ContDiffBump (3 / 2 : ℝ) := ⟨1 / 2, 9 / 10, by norm_num, by norm_num⟩
  have hc : HasCompactSupport (fun x : ℝ => (b x : ℂ)) :=
    b.hasCompactSupport.comp_left Complex.ofReal_zero
  have hs : ContDiff ℝ ∞ (fun x : ℝ => (b x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp b.contDiff
  refine ⟨hc.toSchwartzMap hs, fun x => by simp, fun x => by simpa using b.nonneg, ?_, ?_⟩
  · intro x h1 h2
    have : b x = 1 := b.one_of_mem_closedBall (by
      rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
      change -(1 / 2 : ℝ) ≤ _ ∧ _ ≤ (1 / 2 : ℝ)
      constructor <;> linarith)
    simp [this]
  · intro x hx
    have hx' : b x ≠ 0 := by simpa using hx
    have := b.support_eq ▸ (Function.mem_support.mpr hx')
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at this
    change -(9 / 10 : ℝ) < _ ∧ _ < (9 / 10 : ℝ) at this
    constructor <;> linarith [this.1, this.2]

/-- Direct-side square weight `x ↦ W(x²)`. -/
def directWeight (W : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLM ℝ (g := fun x : ℝ ↦ x ^ 2) (by fun_prop)
    ⟨1, 1, fun x ↦ by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, pow_one, abs_of_nonneg (sq_nonneg x)]
      nlinarith [sq_nonneg (|x| - 1), abs_nonneg x, sq_abs x]⟩ W

theorem directWeight_apply (W : 𝓢(ℝ, ℂ)) (x : ℝ) : directWeight W x = W (x ^ 2) := by
  simp [directWeight]

/-- The scaling `t ↦ (2/√3) t` from the real line into `ℂ`. -/
def dualScale : ℝ →L[ℝ] ℂ := (2 / √3 : ℝ) • Complex.ofRealCLM

lemma dualScale_apply (t : ℝ) : dualScale t = ((2 / √3 * t : ℝ) : ℂ) := by
  simp [dualScale, Complex.ofRealCLM_apply]

/-- Dual-side square weight `x ↦ 𝒯W(x²)`: the slice `t ↦ (2/√3) 𝓕(z ↦ W(|z|²))((2/√3) t)` of
the planar Fourier transform. It equals `gaoZhaoTransform W` (`dualWeight_apply`). -/
def dualWeight (W : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  ((2 / √3 : ℝ) : ℂ) • SchwartzMap.compCLM ℝ (g := dualScale) dualScale.hasTemperateGrowth
    ⟨1, 1, fun t => by
      have h3 : (0 : ℝ) < √3 := by positivity
      have ha : 1 ≤ 2 / √3 := by
        rw [le_div_iff₀ h3, one_mul]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
      rw [dualScale_apply, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 / √3), pow_one, one_mul]
      nlinarith [abs_nonneg t]⟩
    (𝓕 (radialSchwartz W one_pos))

lemma dualWeight_apply_fourier (W : 𝓢(ℝ, ℂ)) (t : ℝ) :
    dualWeight W t = ((2 / √3 : ℝ) : ℂ) * 𝓕 (radialSchwartz W one_pos) (dualScale t) := by
  simp only [dualWeight, smul_apply, SchwartzMap.compCLM_apply, Function.comp_apply,
    smul_eq_mul]

theorem dualWeight_apply (W : 𝓢(ℝ, ℂ)) (t : ℝ) : dualWeight W t = gaoZhaoTransform W t := by
  have h3 : (0 : ℝ) < √3 := by positivity
  rw [dualWeight_apply_fourier, dualScale_apply, fourier_radialSchwartz W one_pos]
  have hn : √1 * ‖((2 / √3 * t : ℝ) : ℂ)‖ * (√3 / 2) = |t| := by
    rw [Real.sqrt_one, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 2 / √3)]
    field_simp
  have habs : gaoZhaoTransform W |t| = gaoZhaoTransform W t := by
    rcases le_total 0 t with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_nonpos h0, Majorant.gaoZhaoTransform_neg]
  rw [hn, habs, Complex.ofReal_one, one_mul, ← mul_assoc]
  have : ((2 / √3 : ℝ) : ℂ) * ((√3 : ℝ) / 2 : ℂ) = 1 := by
    push_cast
    field_simp
  rw [this, one_mul]

/-- The transform `𝒯 f (v) = gaoZhaoTransform f (√v)` of the norm variable. -/
def sqTransform (f : 𝓢(ℝ, ℂ)) (v : ℝ) : ℂ := gaoZhaoTransform f (√v)

/-- The zero-frequency constant `c₀ ∫₀^∞ f` of the ordinary Poisson formula [(E2)](../../../docs/gl-sieve/examples.md#eq-e2). -/
def zeroMode (f : 𝓢(ℝ, ℂ)) : ℂ := gaoZhaoTransform f 0 / Nat.card 𝓔ˣ

end Masullo.QRH.MeanSquare
