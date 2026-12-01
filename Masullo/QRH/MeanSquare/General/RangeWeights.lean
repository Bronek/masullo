import Masullo.QRH.MeanSquare.General.FiveErrors
import Masullo.QRH.MeanSquare.SieveErrors

/-! # The minimum of the two scale weights in [(12)](../../../../docs/gl-sieve/report.md#eq-12 "Report, §4") -/

noncomputable section
open Classical NumberField Ideal Finset

namespace Masullo.QRH.MeanSquare.General.ErrorBlock.FixedGcdData

variable {k : Type} [Field k] [NumberField k]
variable {s : Ideal (𝓞 k)} {H : Ideal (𝓞 k) → Ideal (𝓞 k) → ℂ} {Q : ErrorBlock s H}
variable (D : FixedGcdData Q)

private lemma lower_weight {A V u m L ell Ξ d : ℝ} (hA : 0 ≤ A) (hu : 0 < u)
    (hm : 0 ≤ m) (hd : 0 < d) (hl : 0 < ell) (hΞ : 0 < Ξ) (hC : 1 ≤ 4*Ξ/ell)
    (hAV : A*u ≤ m*V) (hAL : A ≤ L) (hcut : ell*V/Ξ ≤ 4*u*d) :
    A*(√d)⁻¹ ≤ (4*Ξ/ell*m)*√d ∧ A*(√d)⁻¹ ≤ (4*Ξ/ell*L)/√d := by
  have hV : V ≤ (4*Ξ/ell)*(u*d) := by
    have := (div_le_iff₀ hΞ).mp hcut
    calc V ≤ (4*u*d*Ξ)/ell := (le_div_iff₀ hl).mpr (by linarith)
         _ = _ := by ring
  have hd' := Real.sqrt_pos.mpr hd
  have hAd : A ≤ 4*Ξ/ell*m*d := (mul_le_mul_iff_left₀ hu).mp
    (calc A*u ≤ m*V := hAV
          _ ≤ m*((4*Ξ/ell)*(u*d)) := by gcongr
          _ = 4*Ξ/ell*m*d*u := by ring)
  rw [← div_eq_mul_inv]
  constructor
  · apply (div_le_iff₀ hd').mpr
    rwa [mul_assoc,Real.mul_self_sqrt hd.le]
  · exact div_le_div_of_nonneg_right (hAL.trans (le_mul_of_one_le_left (hA.trans hAL) hC)) hd'.le

private lemma scales_identity {M B P E : ℝ} (hM : 0 < M) (hB : 0 < B) (hP : 0 < P) (hE : 0 ≤ E) :
    M/P*(P*√(E/(B*M))) = √(M/B)*√E := by
  rw [Real.sqrt_div hE,Real.sqrt_mul hB.le,Real.sqrt_div hM.le]
  have hr := Real.sqrt_pos.mpr hM
  have hb := Real.sqrt_pos.mpr hB
  field_simp
  rw [Real.sq_sqrt hM.le]
  ring

/-- On every dyadic divisor block meeting the indicated range, both bounds in
the minimum of [(12)](../../../../docs/gl-sieve/report.md#eq-12 "Report, §4") hold. The loss is uniform in the outer divisor. -/
theorem weight_bounds (i : FixedGcdError) {e : Ideal (𝓞 k)} (he : e ∈ idealDivisors (s*D.g))
    (u v : ℕ) (hΞ : 1 ≤ D.Ξ)
    (hr : (D.region i e).meets (if i.dual then 1 else absNorm e) (divisorScale u v)) :
    let C := 4*D.Ξ/lambda (s := s)
    let m := if i.dual then D.M/Q.P else 1
    let L := √(D.M/Q.B)
    let d := divisorScale u v
    D.weight i e u v ≤ (C*m)*√d ∧ D.weight i e u v ≤ (C*L)/√d := by
  intro C m L d
  let V := D.scale i e
  let E : ℝ := absNorm e
  let ell := lambda (s := s)
  have hM := D.posM
  have hP := Q.posP
  have hB := D.posB
  have hΞ₀ := D.posΞ
  have hsg := mul_ne_zero D.goodS.ne_zero D.goodG.ne_zero
  have hE : 1 ≤ E := by
    dsimp [E]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr
      (ne_zero_of_dvd_ne_zero hsg ((mem_idealDivisors hsg).mp he)))
  have hS : 1 ≤ (absNorm s : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr D.goodS.ne_zero)
  have hell : 0 < ell := by dsimp [ell,lambda]; positivity
  have hell' : ell ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
  have hC : 1 ≤ C := (le_div_iff₀ hell).mpr (by linarith)
  have hE₀ := zero_lt_one.trans_le hE
  have hEr := Real.one_le_sqrt.mpr hE
  have hd : 0 < d := by dsimp [d,divisorScale]; positivity
  have hL : 0 ≤ L := Real.sqrt_nonneg _
  have hm : 0 ≤ m := by cases i <;> dsimp [m,FixedGcdError.dual] <;> positivity
  have hV : 0 ≤ V := by cases i <;> dsimp [V,scale,FixedGcdError.dual] <;> positivity
  have hscale := scales_identity hM hB hP hE₀.le
  by_cases hi : i = .dualConstant
  · subst i
    change 1*d ≤ 2*(Q.P*√(E/(Q.B*D.M)))*D.Ξ at hr
    have hconst : D.M/(Q.P*E) ≤ D.M/Q.P := by rw [← div_div]; exact div_le_self (by positivity) hE
    have hc₂ : 2*D.Ξ ≤ C := (le_div_iff₀ hell).mpr (by nlinarith [mul_le_mul_of_nonneg_left hell' D.posΞ.le])
    have hsmall : D.M/(Q.P*E)*d ≤ C*L := by
      calc D.M/(Q.P*E)*d ≤ D.M/(Q.P*E)*(2*(Q.P*√(E/(Q.B*D.M)))*D.Ξ) :=
             mul_le_mul_of_nonneg_left (by linarith) (by positivity)
           _ = (2*D.Ξ)*(L*√E/E) := by dsimp [L]; rw [← hscale]; ring
           _ ≤ (2*D.Ξ)*L := by
             gcongr
             exact (div_le_iff₀ hE₀).mpr (mul_le_mul_of_nonneg_left (by nlinarith [Real.sq_sqrt hE₀.le, sq_nonneg (√E-1)] : √E ≤ E) hL)
           _ ≤ _ := by gcongr
    constructor
    · change D.M/(Q.P*E)*√d ≤ (C*(D.M/Q.P))*√d
      gcongr
      exact hconst.trans (le_mul_of_one_le_left (by positivity) hC)
    · change D.M/(Q.P*E)*√d ≤ C*L/√d
      apply (le_div_iff₀ (Real.sqrt_pos.mpr hd)).mpr
      rwa [mul_assoc, Real.mul_self_sqrt hd.le]
  · let u₀ := if i.dual then (1:ℝ) else E
    have hu : 0 < u₀ := by cases i <;> dsimp [u₀,FixedGcdError.dual] <;> positivity
    have hlow : ell*V/D.Ξ ≤ 2*V*D.Ξ := by
      calc ell*V/D.Ξ ≤ ell*V := div_le_self (mul_nonneg hell.le hV) hΞ
           _ ≤ 1*V := by gcongr
           _ ≤ 2*V*D.Ξ := by nlinarith [le_mul_of_one_le_right hV hΞ]
    have hcut : ell*V/D.Ξ ≤ 4*u₀*d := by
      cases i <;> first | contradiction | exact hlow.trans hr.le | exact hr.1.le
    have hAV : D.outerScale i e*u₀ ≤ m*V := by
      cases i <;> first | contradiction | change L/√E*1 ≤ D.M/Q.P*(Q.P*√(E/(Q.B*D.M))) |
        change L/E*E ≤ 1*L
      all_goals first | (rw [div_mul_cancel₀ _ hE₀.ne',one_mul]) |
        (rw [mul_one,hscale]; exact (div_le_self hL hEr).trans (le_mul_of_one_le_right hL hEr))
    have hAL : D.outerScale i e ≤ L := by cases i <;> first | contradiction | exact div_le_self hL hEr | exact div_le_self hL hE
    have hA : 0 ≤ D.outerScale i e := by cases i <;> dsimp [outerScale] <;> positivity
    simpa only [weight,hi,↓reduceIte] using lower_weight hA hu hm hd hell hΞ₀ hC hAV hAL hcut

/-- Substitution of the two transposed cutoff estimates [(13)](../../../../docs/gl-sieve/report.md#eq-13 "Report, §5") in a single
meeting block. This retains the factor M on the dual side and P on the direct side. -/
theorem weight_geom_le (i : FixedGcdError) {e : Ideal (𝓞 k)} (he : e ∈ idealDivisors (s*D.g))
    (u v : ℕ) (hΞ : 1 ≤ D.Ξ) (hB : 1 ≤ Q.B) (hP : 1 ≤ Q.P)
    {Ct η α : ℝ} (ht : 0 ≤ Ct) (hη : 0 ≤ η)
    (hL : ∀ j, Q.L j = Ct*(2*Q.B*(2*Q.P/2^j))^η*(2*Q.P/2^j+(2*Q.B)^α))
    (hr : (D.region i e).meets (if i.dual then 1 else absNorm e) (divisorScale u v)) :
    let C := 4*D.Ξ/lambda (s := s)
    D.weight i e u v * Q.geom u v ≤ Ct*(4*Q.B*Q.P)^η*
      (3*(C*(if i.dual then D.M else Q.P)) + 2*(C*√(D.M/Q.B)*(2*Q.B)^α)) := by
  intro C
  obtain ⟨h₁,h₂⟩ := D.weight_bounds i he u v hΞ hr
  let m := if i.dual then D.M/Q.P else 1
  have hm : 0 ≤ m := by cases i <;> dsimp [m,FixedGcdError.dual] <;> positivity [D.posM,Q.posP]
  have hC : 0 ≤ C := by dsimp [C,lambda]; positivity [D.posΞ]
  have hq : 0 ≤ D.weight i e u v := by
    cases i <;> dsimp [weight,outerScale,divisorScale] <;> positivity [D.posM,Q.posP,D.posB]
  have hmp : C*m*Q.P = C*(if i.dual then D.M else Q.P) := by
    dsimp [m]
    split_ifs <;> field_simp [Q.posP.ne']
  unfold geom
  rw [hL,hL,← hmp]
  exact cutoff_weight_le (D₁ := (2:ℝ)^u) (D₂ := (2:ℝ)^v) ht hη hq (mul_nonneg hC hm) (mul_nonneg hC (Real.sqrt_nonneg _))
    hB hP (one_le_pow₀ (by norm_num)) (one_le_pow₀ (by norm_num)) h₁ h₂

end Masullo.QRH.MeanSquare.General.ErrorBlock.FixedGcdData
