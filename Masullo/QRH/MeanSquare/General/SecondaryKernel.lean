import Masullo.QRH.MeanSquare.General.DualSecondary

/-! # Applying logarithmic derivative bounds to the two secondary kernels -/

noncomputable section

open Classical NumberField Ideal Finset

namespace Masullo.QRH.MeanSquare.General

/-- The part of the Mellin estimate [(A6)](../../../../docs/gl-sieve/archimedean.md#eq-a6 "Archimedean, §1") used by the finite error sums. The input
is `J(exp y)` and its first two derivatives. Section 1 of the archimedean appendix derives [(A5)](../../../../docs/gl-sieve/archimedean.md#eq-a5 "Archimedean, §1")–[(A6)](../../../../docs/gl-sieve/archimedean.md#eq-a6 "Archimedean, §1") using Stirling's formula. -/
def LogKernelBound (J : ℝ → ℂ) (r : ℕ) (C : ℝ) : Prop :=
  let F := fun y => J (Real.exp y)
  ContDiff ℝ 2 F ∧ ∀ y : ℝ,
    let bound := C*(1+max 0 (-y))^r
    ‖F y‖ ≤ bound ∧ ‖deriv F y‖ ≤ bound ∧ ‖deriv (deriv F) y‖ ≤ bound

lemma LogKernelBound.shift {J : ℝ → ℂ} {r : ℕ} {C z l : ℝ} (h : LogKernelBound J r C)
    (hC : 0 ≤ C) (hz : l ≤ z) :
    let f := fun y => J (Real.exp (z+y))
    let A := C*(1+max 0 (-l))^r
    ContDiff ℝ 2 f ∧ ‖f 0‖ ≤ A ∧ (∀ y ∈ Set.Icc 0 (Real.log 2), ‖deriv f y‖ ≤ A) ∧
      ∀ y ∈ Set.Icc 0 (Real.log 2), ‖deriv (deriv f) y‖ ≤ A := by
  let F := fun y => J (Real.exp y)
  have hle {y : ℝ} (hy : l ≤ y) : C*(1+max 0 (-y))^r ≤ C*(1+max 0 (-l))^r := by gcongr
  refine ⟨h.1.comp (contDiff_const.add contDiff_id), by simpa using (h.2 z).1.trans (hle hz), ?_, ?_⟩
  · intro y hy
    change ‖deriv (fun t => F (z+t)) y‖ ≤ _
    rw [deriv_comp_const_add]
    exact (h.2 _).2.1.trans (hle (by linarith [hy.1]))
  · intro y hy
    change ‖deriv (deriv (fun t => F (z+t))) y‖ ≤ _
    simp_rw [show deriv (fun t => F (z+t)) = fun t => deriv F (z+t) from
      funext (fun t => deriv_comp_const_add F z t), deriv_comp_const_add]
    exact (h.2 _).2.2.trans (hle (by linarith [hy.1]))

variable {K : Type} [Field K] [NumberField K]
local notation "𝓘" => Ideal (𝓞 K)
variable {s : Ideal (𝓞 K)} {H : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ}

namespace ErrorBlock

variable (Q : ErrorBlock s H)

/-- The secondary sum over nonzero ideals `j` up to a real cutoff. -/
def secondaryIndices (K : Type) [Field K] [NumberField K] (L : ℝ) : Finset (Ideal (𝓞 K)) :=
  (idealsLe K L).erase 0

/-- `C₁` in the proof of [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4"), before multiplying by the two logarithmic column phases. -/
def secondaryScale (M E x : ℝ) (a d j : 𝓘) :=
  (absNorm j : ℝ) * Q.P * √(E/(M*(x*absNorm a))) / absNorm d

/-- On the middle range the transformed scale has a uniform positive lower bound.
Here `x=N(a₁) ≤ S` and `S=N(s)`. -/
lemma secondaryScale_lower {M E x S Ξ : ℝ} (hM : 0 < M) (hE : 0 < E) (hx : 0 < x)
    (hxS : x ≤ S) (hB : 0 < Q.B) (hΞ : 0 < Ξ) {a d j : 𝓘} (ha : a ∈ Q.rows)
    (hd : d ≠ 0) (hj : j ≠ 0)
    (hm : (absNorm d : ℝ) ≤ 2*(Q.P*√(E/(Q.B*M)))*Ξ) :
    (√(2*S))⁻¹/(2*Ξ) ≤ Q.secondaryScale M E x a d j := by
  have hS : 0 < S := hx.trans_le hxS
  have hP := Q.posP
  have hNa := ((mem_cutoff (by positivity : 0 ≤ 2*Q.B)).mp (Q.subset ha)).1
  have hNa₀ : 0 < (absNorm a : ℝ) := hB.trans_le (Q.lower _ ha)
  have hNd : 0 < (absNorm d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hd)
  have hNj : (1:ℝ) ≤ absNorm j := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr hj)
  have hs : √(E/(Q.B*M)) / √(2*S) ≤ √(E/(M*(x*absNorm a))) := by
    rw [← Real.sqrt_div (by positivity : 0 ≤ E/(Q.B*M))]
    apply Real.sqrt_le_sqrt
    rw [div_div]
    apply div_le_div_of_nonneg_left hE.le (by positivity)
    calc M*(x*absNorm a) ≤ M*(S*(2*Q.B)) := by gcongr
         _ = _ := by ring
  unfold secondaryScale
  rw [le_div_iff₀ hNd]
  calc _ ≤ (√(2*S))⁻¹/(2*Ξ) * (2*(Q.P*√(E/(Q.B*M)))*Ξ) := by gcongr
       _ = Q.P * (√(E/(Q.B*M))/√(2*S)) := by field_simp
       _ ≤ (absNorm j : ℝ) * Q.P * √(E/(M*(x*absNorm a))) :=
         mul_le_mul (le_mul_of_one_le_left hP.le hNj) hs (by positivity) (by positivity)

/-- Back on the original column shell the logarithmic argument is exactly
`N(j) √(E N(bc)/(M N(a₁a))) / N(d)`, the argument of `J₁` in [(11)](../../../../docs/gl-sieve/report.md#eq-11 "Report, §4"). -/
theorem secondaryScale_on_shell {M E x : ℝ} (hM : 0 < M) (hE : 0 < E) (hx : 0 < x)
    {a b c d j : 𝓘} (ha : a ≠ 0) (hd : d ≠ 0) (hj : j ≠ 0)
    (hb : b ∈ shell s Q.P) (hc : c ∈ shell s Q.P) :
    Real.exp (Real.log (Q.secondaryScale M E x a d j) +
      (columnLog Q.P (absNorm b) + columnLog Q.P (absNorm c))) =
      (absNorm j : ℝ)*√(E*absNorm (b*c)/(M*(x*absNorm a))) / absNorm d := by
  have pos {n : 𝓘} (hn : n ≠ 0) : 0 < (absNorm n : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hn)
  have hP := Q.posP
  have ha₀ := pos ha
  have hd₀ := pos hd
  have hj₀ := pos hj
  have hcol {u : 𝓘} (hu : u ∈ shell s Q.P) :
      Real.exp (columnLog Q.P (absNorm u)) = √((absNorm u : ℝ)/Q.P) := by
    have h1 : 1 ≤ (absNorm u : ℝ)/Q.P := (one_le_div hP).mpr ((mem_shell hP.le).mp hu).1.le
    have h2 : 0 < (absNorm u : ℝ)/Q.P := zero_lt_one.trans_le h1
    rw [columnLog, max_eq_right h1, Real.sqrt_eq_rpow, Real.rpow_def_of_pos h2]
    congr 1
    ring
  have hCs : 0 < Q.secondaryScale M E x a d j := by unfold secondaryScale; positivity
  rw [Real.exp_add, Real.exp_add, Real.exp_log hCs, hcol hb, hcol hc, secondaryScale, map_mul,
    Nat.cast_mul, ← Real.sqrt_mul (by positivity : 0 ≤ (absNorm b : ℝ)/Q.P)]
  have hroot : √(E/(M*(x*absNorm a))) * √((absNorm b : ℝ)/Q.P*(absNorm c/Q.P)) =
      √(E*(absNorm b*absNorm c)/(M*(x*absNorm a))) / Q.P := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_sq hP.le]
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    rw [Real.sqrt_sq hP.le]
    ring
  linear_combination (norm := (field_simp [hP.ne']; ring)) ((absNorm j : ℝ)*Q.P/absNorm d) * hroot

/-- E₃ for fixed `e,a₁`, with the complete finite secondary sum and its logarithmic
loss. `J` is the general-signature secondary transform, evaluated on positive arguments. -/
theorem dualSecondary_le (hH : MultiplicativeEntries s H) {M E x S Ξ : ℝ}
    (hM : 0 < M) (hB : 0 < Q.B) (hE : 0 < E) (hx : 1 ≤ x) (hxS : x ≤ S)
    (hΞ : 0 < Ξ) {r : ℕ} {C : ℝ} (hC : 0 ≤ C) (J : ℝ → ℂ)
    (hJ : LogKernelBound J r C) (lo Lsec : ℝ) (hlo : 0 ≤ lo) (v v' : 𝓘 → ℂ)
    {W : ℝ} (hW : 0 ≤ W)
    (hm : ∀ i ∈ Q.scales, ∀ j ∈ Q.scales, lo < 4*divisorScale i j →
      divisorScale i j ≤ 2*(Q.P*√(E/(Q.B*M)))*Ξ → (√(divisorScale i j))⁻¹ * Q.geom i j ≤ W) :
    let hi := 2*(Q.P*√(E/(Q.B*M)))*Ξ
    let js := secondaryIndices K Lsec
    let l := Real.log ((√(2*S))⁻¹/(2*Ξ))
    ‖∑ j ∈ js, Q.coupled (.middle lo hi)
      (fun a _ => ((√(M/(x*absNorm a))/√E : ℝ) : ℂ))
      (fun a d y => J (Real.exp (Real.log (Q.secondaryScale M E x a d j) + y))) v v'‖ ≤
      js.card * ((1+Real.log 2/2)^2 * (Q.cost * (√(M/Q.B)/√E) *
        (C*(1+max 0 (-l))^r) * W * √(Q.energy v) * √(Q.energy v'))) := by
  dsimp only
  refine (norm_sum_le _ _).trans ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine sum_le_sum fun j hj => Q.coupled_le hH _ _ _ v v' (by positivity) (by positivity) hW ?_ ?_ ?_
  · intro a ha _ _
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right (Q.root_height_le hM.le hx hB ha) (by positivity)
  · intro a ha d hd
    have hd₀ : d ≠ 0 := fun h => by have := hd.1; simp [h] at this; linarith
    have hj₀ := (Finset.mem_erase.mp hj).1
    have h := Q.secondaryScale_lower hM hE (by linarith : 0 < x) hxS hB hΞ ha hd₀ hj₀ hd.2
    have hS : 0 < S := by linarith
    exact hJ.shift hC (Real.log_le_log (by positivity) h)
  · intro i hi j hj hr
    exact hm i hi j hj (by simpa [DivisorRange.meets] using hr.1)
      (by simpa [DivisorRange.meets] using hr.2)

end ErrorBlock
end Masullo.QRH.MeanSquare.General
