import Masullo.QRH.MeanSquare.SieveWeight

/-!
# The common main-term constant

The direct and dual main terms in [§5, (14)](../../../docs/gl-sieve/report.md#eq-14) have the same scalar factor because `∫₀^∞ 𝒯W(x²) dx = ∫₀^∞ W(x²) dx`. With `F(z) = W(|z|²)` on `ℂ`,
`𝒯W(x²) = gaoZhaoTransform W x` is the slice `(2/√3) 𝓕F((2/√3) x)` of the planar Fourier
transform. The Mellin form of the equal half-moments follows from [§1, (A3)](../../../docs/gl-sieve/archimedean.md#eq-a3).
Integrating the slice over the real line integrates `F` over the imaginary axis:
by Fubini `s ↦ 𝓕F(s)` is the one-dimensional transform of `p(x) = ∫ F(x + iy) dy`, and
Fourier inversion at zero gives `∫ 𝓕p = p(0) = ∫ W(y²) dy`.

Polar coordinates turn `gaoZhaoTransform f 0` into a fixed multiple of `∫₀^∞ f`, so
`zeroMode_dualWeight` follows.
-/

noncomputable section

open NumberField MeasureTheory Set Module
open scoped SchwartzMap FourierTransform ComplexConjugate RealInnerProductSpace

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

/-! ### Polar coordinates -/

lemma integral_Ioi_mul_comp_sq (f : ℝ → ℂ) :
    ∫ y in Ioi (0 : ℝ), y • f (y ^ 2) = (1 / 2 : ℝ) • ∫ u in Ioi (0 : ℝ), f u := by
  rw [← integral_comp_rpow_Ioi_of_pos (g := f) (p := 2) two_pos, ← integral_smul]
  refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
  rw [smul_smul, show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, Real.rpow_two]
  congr 1
  ring

/-- `∫_ℂ f(|z|²) dz` is a fixed multiple of `∫₀^∞ f`. -/
lemma integral_normSq_eq (f : ℝ → ℂ) :
    ∫ z : ℂ, f (Complex.normSq z) =
      ((finrank ℝ ℂ • volume.real (Metric.ball (0 : ℂ) 1)) * (1 / 2 : ℝ) : ℝ) •
        ∫ u in Ioi (0 : ℝ), f u := by
  have h := integral_fun_norm_addHaar (volume : Measure ℂ) (fun r => f (r ^ 2))
  simp only [← Complex.normSq_eq_norm_sq] at h
  rw [h, Complex.finrank_real_complex, show 2 - 1 = 1 by rfl]
  simp only [pow_one]
  rw [integral_Ioi_mul_comp_sq, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, smul_smul,
    nsmul_eq_mul]

/-- `gaoZhaoTransform f 0` is `(2/√3) ∫_ℂ f(|z|²) dz`. -/
lemma gaoZhaoTransform_zero_eq (f : 𝓢(ℝ, ℂ)) :
    gaoZhaoTransform f 0 = ((2 / √3 : ℝ) : ℂ) * ∫ z : ℂ, f (Complex.normSq z) := by
  have h := fourier_radialSchwartz f one_pos 0
  rw [norm_zero, mul_zero, zero_mul] at h
  rw [SchwartzMap.fourier_coe, Real.fourier_eq] at h
  simp only [inner_zero_right, neg_zero, AddChar.map_zero_eq_one, one_smul,
    radialSchwartz_apply, div_one] at h
  rw [h]
  have : (√3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  push_cast
  field_simp

/-- `zeroMode f` is a fixed multiple of `∫₀^∞ f`. -/
lemma zeroMode_eq (f : 𝓢(ℝ, ℂ)) :
    zeroMode f = ((2 / √3 : ℝ) : ℂ) *
      (((finrank ℝ ℂ • volume.real (Metric.ball (0 : ℂ) 1)) * (1 / 2 : ℝ) : ℝ) : ℂ) *
        (∫ u in Ioi (0 : ℝ), f u) / Nat.card 𝓔ˣ := by
  rw [zeroMode, gaoZhaoTransform_zero_eq, integral_normSq_eq, Complex.real_smul, mul_assoc]

/-! ### Even functions on the line -/

lemma integral_eq_two_mul_Ioi {g : ℝ → ℂ} (hg : Integrable g) (he : ∀ x, g (-x) = g x) :
    ∫ x, g x = 2 * ∫ x in Ioi (0 : ℝ), g x := by
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) hg, compl_Ioi,
    ← neg_zero, ← integral_comp_neg_Ioi, neg_zero]
  simp only [he]
  ring

/-! ### The slice -/

/-- `F(z) = W(|z|²)` on `ℝ × ℝ`. -/
def planeWeight (W : 𝓢(ℝ, ℂ)) (p : ℝ × ℝ) : ℂ := W (p.1 ^ 2 + p.2 ^ 2)

lemma planeWeight_equiv (W : 𝓢(ℝ, ℂ)) (z : ℂ) :
    planeWeight W (Complex.measurableEquivRealProd z) = radialSchwartz W one_pos z := by
  rw [radialSchwartz_apply, div_one, Complex.normSq_apply, planeWeight]
  simp [sq]

lemma integrable_planeWeight (W : 𝓢(ℝ, ℂ)) : Integrable (planeWeight W) := by
  have h := Complex.volume_preserving_equiv_real_prod
  rw [← h.integrable_comp_emb Complex.measurableEquivRealProd.measurableEmbedding]
  simpa only [Function.comp_def, planeWeight_equiv] using (radialSchwartz W one_pos).integrable

/-- The marginal `p(x) = ∫ W(x² + y²) dy`. -/
def marginal (W : 𝓢(ℝ, ℂ)) (x : ℝ) : ℂ := ∫ y, planeWeight W (x, y)

lemma integrable_marginal (W : 𝓢(ℝ, ℂ)) : Integrable (marginal W) :=
  (integrable_planeWeight W).integral_prod_left

lemma continuous_marginal (W : 𝓢(ℝ, ℂ)) : Continuous (marginal W) := by
  set C := SchwartzMap.seminorm ℝ 0 0 W + SchwartzMap.seminorm ℝ 1 0 W
  have hb : ∀ u : ℝ, 0 ≤ u → ‖W u‖ ≤ C * (1 + u)⁻¹ := by
    intro u hu
    have h0 := SchwartzMap.norm_le_seminorm ℝ W u
    have h1 := SchwartzMap.le_seminorm' ℝ 1 0 W u
    rw [pow_one, iteratedDeriv_zero, abs_of_nonneg hu] at h1
    rw [le_mul_inv_iff₀ (by positivity)]
    change ‖W u‖ * (1 + u) ≤ _
    nlinarith
  refine continuous_of_dominated (bound := fun y => C * (1 + y ^ 2)⁻¹) (fun x => ?_)
    (fun x => Filter.Eventually.of_forall fun y => ?_) ((integrable_inv_one_add_sq).const_mul C)
    (Filter.Eventually.of_forall fun y => ?_)
  · exact (W.continuous.comp (by fun_prop)).aestronglyMeasurable
  · refine (hb _ (by positivity)).trans ?_
    have hC : 0 ≤ C := by positivity
    gcongr
    nlinarith [sq_nonneg x]
  · exact W.continuous.comp (by fun_prop)

/-- The slice `s ↦ 𝓕F(s)` of the planar transform along the real axis. -/
def sliceSchwartz (W : 𝓢(ℝ, ℂ)) : 𝓢(ℝ, ℂ) :=
  SchwartzMap.compCLM ℝ (g := Complex.ofRealCLM) Complex.ofRealCLM.hasTemperateGrowth
    ⟨1, 1, fun t => by simp [Complex.norm_real]⟩ (𝓕 (radialSchwartz W one_pos))

lemma sliceSchwartz_apply (W : 𝓢(ℝ, ℂ)) (s : ℝ) :
    sliceSchwartz W s = 𝓕 (radialSchwartz W one_pos) (s : ℂ) := by
  simp only [sliceSchwartz, SchwartzMap.compCLM_apply, Function.comp_apply,
    Complex.ofRealCLM_apply]

/-- Fubini: the slice is the one-dimensional transform of the marginal. -/
lemma fourier_marginal (W : 𝓢(ℝ, ℂ)) (s : ℝ) : 𝓕 (marginal W) s = sliceSchwartz W s := by
  rw [sliceSchwartz_apply, SchwartzMap.fourier_coe, Real.fourier_eq, Real.fourier_eq]
  set Φ : ℝ × ℝ → ℂ := fun p => (𝐞 (-(p.1 * s)) : ℂ) * planeWeight W p
  have hΦ : Integrable Φ := by
    refine (integrable_planeWeight W).bdd_mul (c := 1) ?_ (Filter.Eventually.of_forall
      fun p => by simp)
    exact (continuous_subtypeVal.comp (Real.continuous_fourierChar.comp
      (by fun_prop : Continuous fun p : ℝ × ℝ => -(p.1 * s)))).aestronglyMeasurable
  have hpt : ∀ v : ℂ, 𝐞 (-⟪v, (s : ℂ)⟫) • radialSchwartz W one_pos v =
      Φ (Complex.measurableEquivRealProd v) := by
    intro v
    rw [Circle.smul_def, smul_eq_mul, Complex.inner, ← planeWeight_equiv]
    simp only [Φ, Complex.measurableEquivRealProd_apply, Complex.mul_re, Complex.ofReal_re,
      Complex.conj_re, Complex.ofReal_im, Complex.conj_im, zero_mul, sub_zero, mul_comm s]
  have h2 : ∫ v : ℂ, 𝐞 (-⟪v, (s : ℂ)⟫) • radialSchwartz W one_pos v = ∫ p, Φ p := by
    simp_rw [hpt]
    exact Complex.volume_preserving_equiv_real_prod.integral_comp' Φ
  rw [h2, Measure.volume_eq_prod, integral_prod Φ hΦ]
  congr 1 with x
  rw [Circle.smul_def, smul_eq_mul, marginal, ← integral_const_mul]
  simp [Φ, mul_comm x s]

lemma integral_sliceSchwartz (W : 𝓢(ℝ, ℂ)) : ∫ s, sliceSchwartz W s = ∫ y, W (y ^ 2) := by
  have hF : Integrable (𝓕 (marginal W)) := by
    rw [show 𝓕 (marginal W) = sliceSchwartz W from funext (fourier_marginal W)]
    exact (sliceSchwartz W).integrable
  have h := congrFun ((continuous_marginal W).fourierInv_fourier_eq (integrable_marginal W) hF) 0
  rw [Real.fourierInv_eq] at h
  simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul, fourier_marginal] at h
  rw [h, marginal]
  simp [planeWeight]

/-- `∫_ℝ 𝒯W(x²) dx = ∫_ℝ W(x²) dx`. -/
lemma integral_dualWeight (W : 𝓢(ℝ, ℂ)) : ∫ t, dualWeight W t = ∫ y, W (y ^ 2) := by
  have h3 : (0 : ℝ) < √3 := by positivity
  have ha : (0 : ℝ) < 2 / √3 := by positivity
  simp_rw [dualWeight_apply_fourier, dualScale_apply]
  rw [integral_const_mul, ← integral_sliceSchwartz]
  simp_rw [← sliceSchwartz_apply]
  rw [Measure.integral_comp_mul_left (fun s => sliceSchwartz W s) (2 / √3), Complex.real_smul,
    ← mul_assoc, abs_of_pos (inv_pos.mpr ha)]
  rw [← Complex.ofReal_mul, mul_inv_cancel₀ ha.ne', Complex.ofReal_one, one_mul]

/-- The common main-term constant: `∫₀^∞ 𝒯W(x²) dx = ∫₀^∞ W(x²) dx` (GL 257–258). -/
theorem zeroMode_dualWeight (W : 𝓢(ℝ, ℂ)) :
    zeroMode (dualWeight W) = zeroMode (directWeight W) := by
  rw [zeroMode_eq, zeroMode_eq]
  congr 2
  have hd := integral_eq_two_mul_Ioi (dualWeight W).integrable fun x => by
    rw [dualWeight_apply, dualWeight_apply, Majorant.gaoZhaoTransform_neg]
  have hw := integral_eq_two_mul_Ioi (directWeight W).integrable fun x => by
    rw [directWeight_apply, directWeight_apply, neg_sq]
  have h := integral_dualWeight W
  simp_rw [← directWeight_apply] at h
  rw [hd, hw] at h
  exact mul_left_cancel₀ two_ne_zero h

end Masullo.QRH.MeanSquare
