import Masullo.QRH.MeanSquare.General.MellinSummation

/-! # The three divisor ranges in the square sum at fixed gcd -/

noncomputable section

open Classical NumberField Ideal Finset

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
local notation "𝓘₊" => {a : 𝓘 // a ≠ 0}

lemma tsum_sub_sum_nonzeroUpTo (G : 𝓘 → ℂ)
    (hG : Summable fun j : {j : 𝓘 // j ≠ 0} => G j.1) {L : ℝ} (hL : 0 ≤ L) :
    ∑' j : {j : 𝓘 // j ≠ 0}, G j.1 - ∑ j ∈ ErrorBlock.secondaryIndices k L, G j =
      ∑' j : {j : 𝓘 // j ≠ 0}, if L < (absNorm j.1 : ℝ) then G j.1 else 0 := by
  classical
  set a : {j : 𝓘 // j ≠ 0} → ℂ := fun j => if (absNorm j.1 : ℝ) ≤ L then G j.1 else 0
  set b : {j : 𝓘 // j ≠ 0} → ℂ := fun j => if L < (absNorm j.1 : ℝ) then G j.1 else 0
  have hab : (fun j => G j.1) = a + b := by
    funext j
    simp only [a, b, Pi.add_apply]
    split_ifs with h1 h2 <;> first | (exfalso; linarith) | simp
  set s := (ErrorBlock.secondaryIndices k L).subtype (· ≠ 0)
  have hmem : ∀ j : {j : 𝓘 // j ≠ 0}, j ∈ s ↔ (absNorm j.1 : ℝ) ≤ L := fun j => by
    simp only [s, Finset.mem_subtype, ErrorBlock.secondaryIndices, Finset.mem_erase,
      mem_idealsLe hL]
    simp [show j.val ≠ ⊥ from j.2]
  have ha : HasSum a (∑ j ∈ s, a j) := by
    refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
    have : ¬ (absNorm j.1 : ℝ) ≤ L := fun h => hj ((hmem j).mpr h)
    simp [a, this]
  have hb : Summable b := by
    have : b = (fun j => G j.1) - a := by rw [hab]; abel
    rw [this]
    exact hG.sub ha.summable
  have hsa : ∑ j ∈ s, a j = ∑ j ∈ ErrorBlock.secondaryIndices k L, G j := by
    rw [← Finset.sum_subtype_of_mem G (s := ErrorBlock.secondaryIndices k L) (p := (· ≠ 0))
      (fun x hx => (Finset.mem_erase.mp hx).1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [a, (hmem j).mp hj]
  have h2 : HasSum (a + b) (∑ j ∈ s, a j + ∑' j, b j) := ha.add hb.hasSum
  rw [← hab] at h2
  rw [h2.tsum_eq, hsa]
  ring

/-- Contribution at divisor norm `a`. Completing the first sum over all divisors
gives the Euler factor minus the integral excess above `Z`. -/
def cutSquareTerm (A c : ℂ) (J : ℝ → ℂ) (a V Y Z L : ℝ) : ℂ :=
  if a ≤ Z then A*(V/a : ℝ) + c +
    (if Y < a then (V/a : ℝ) * ∑ j ∈ ErrorBlock.secondaryIndices k L, J ((V/a)*absNorm j) else 0)
  else 0

private lemma norm_ge_one (a : 𝓘₊) : 1 ≤ (absNorm a.val : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr a.property)

/-- Truncation of [(8)](../../../../docs/gl-sieve/report.md#eq-8 "Report, §4") at one divisor. Every positive integral power saving in Ξ
is available uniformly in the scales and in the choice of divisor. -/
theorem squareTerm_remainder {W H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (hs : SquareWeightSummation k W H J) (i : Bool) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ a V Ξ Y Z L : ℝ, 0 < a → 0 < V → 1 ≤ Ξ →
      Y*Ξ ≤ V → V*Ξ ≤ Z → Ξ*Z ≤ L*V →
      ‖(∑' j : 𝓘₊, squareWeight W H i (absNorm j.val/(V/a))) -
        cutSquareTerm (k := k) (halfMoment k W) (zeroResidue k W i) (J i) a V Y Z L‖ ≤ C/Ξ^(n+1) := by
  obtain ⟨A,hA,ha⟩ := idealTail_le k (hs.2.1 i) n
  obtain ⟨B,hB,hb⟩ := idealTail_le k (hs.rapid i) n
  refine ⟨A+B,by positivity,?_⟩
  intro a V Ξ Y Z L ha₀ hV hΞ hY hZ hL
  let u := V/a
  have hu : 0 < u := div_pos hV ha₀
  have hΞ₀ := zero_lt_one.trans_le hΞ
  have hA' : A/Ξ^(n+1) ≤ (A+B)/Ξ^(n+1) := by gcongr; linarith
  have hB' : B/Ξ^(n+1) ≤ (A+B)/Ξ^(n+1) := by gcongr; linarith
  by_cases hz : a ≤ Z
  · rw [cutSquareTerm, ite_eq_left hz, (hs.1 i _ hu).2.2]
    by_cases hy : Y < a
    · have hL₁ : 1 ≤ L := by
        by_contra! hbad
        nlinarith [mul_pos hV (sub_pos.mpr hbad), mul_le_mul_of_nonneg_left hZ hΞ₀.le,
          mul_le_mul_of_nonneg_left hΞ hV.le]
      have harg : Ξ ≤ u*L := by
        dsimp [u]
        rw [div_mul_eq_mul_div, le_div_iff₀ ha₀]
        nlinarith [mul_le_mul_of_nonneg_left hz hΞ₀.le]
      have ht := (hb u L hu hL₁ (hΞ.trans harg) (fun j => L < (absNorm j.val : ℝ)) (fun _ h => h.le)).2
      rw [ite_eq_left hy]
      have he := tsum_sub_sum_nonzeroUpTo (fun a => J i (u*absNorm a)) (hs.1 i _ hu).2.1 (zero_le_one.trans hL₁)
      suffices h :
          ‖(u : ℂ) * ((∑' j : 𝓘₊, J i (u*absNorm j.val)) -
              ∑ j ∈ ErrorBlock.secondaryIndices k L, J i (u*absNorm j))‖ ≤ _ by
        convert h using 2
        dsimp [u]
        ring
      rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
      exact ht.trans ((div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_left₀ hΞ₀.le harg _)).trans hB')
    · have harg : Ξ ≤ u := by
        apply (le_div_iff₀ ha₀).mpr
        nlinarith [mul_le_mul_of_nonneg_right (not_lt.mp hy) hΞ₀.le]
      have ht := (hb u 1 hu le_rfl (by simpa using hΞ.trans harg) (fun _ => True) (fun j _ => norm_ge_one j)).2
      simp only [ite_true, mul_one] at ht
      rw [ite_eq_right hy, add_zero, add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
      exact ht.trans ((div_le_div_of_nonneg_left hB (by positivity) (pow_le_pow_left₀ hΞ₀.le harg _)).trans hB')
  · rw [cutSquareTerm, ite_eq_right hz, sub_zero]
    have harg : Ξ ≤ u⁻¹ := by
      dsimp [u]
      rw [inv_div, le_div_iff₀ hV]
      linarith [not_le.mp hz]
    have hu₁ : 1 ≤ u⁻¹ := hΞ.trans harg
    have ht := (ha u⁻¹ 1 (inv_pos.mpr hu) le_rfl (by simpa using hu₁)
      (fun _ => True) (fun j _ => norm_ge_one j)).2
    simp only [ite_true, mul_one] at ht
    have hfix (j : 𝓘₊) : u⁻¹*absNorm j.val = absNorm j.val/(V/a) := by dsimp [u]; ring
    simp_rw [hfix] at ht
    exact ((le_mul_of_one_le_left (norm_nonneg _) hu₁).trans ht).trans
      ((div_le_div_of_nonneg_left hA (by positivity) (pow_le_pow_left₀ hΞ₀.le harg _)).trans hA')

/-- Equation [(11)](../../../../docs/gl-sieve/report.md#eq-11 "Report, §4") truncated in the three divisor ranges. The count of divisors is
explicit, and the implicit tail constant is independent of the ideal. -/
theorem coprimeSquareTruncation {W H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (hs : SquareWeightSummation k W H J) (i : Bool) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (m : 𝓘), Squarefree m → ∀ V Ξ Y Z L : ℝ, 0 < V → 1 ≤ Ξ →
      Y*Ξ ≤ V → V*Ξ ≤ Z → Ξ*Z ≤ L*V →
      ‖(∑' j : 𝓘₊, if IsCoprime j.val m then squareWeight W H i (absNorm j.val/V) else 0) -
        ∑ d ∈ idealDivisors m, mu d * cutSquareTerm (k := k) (halfMoment k W) (zeroResidue k W i)
          (J i) (absNorm d) V Y Z L‖ ≤ (idealDivisors m).card*(C/Ξ^(n+1)) := by
  obtain ⟨C,hC,h⟩ := squareTerm_remainder hs i n
  refine ⟨C,hC,?_⟩
  intro m hm V Ξ Y Z L hV hΞ hY hZ hL
  rw [coprimeTsum_eq hm (fun a => squareWeight W H i (absNorm a/V)) (hs.1 i _ hV).1, ← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul, ← sum_const]
  apply sum_le_sum
  intro d hd
  have hd₀ := ne_zero_of_dvd_ne_zero hm.ne_zero ((mem_idealDivisors hm.ne_zero).mp hd)
  have hratio (a : 𝓘) : (absNorm (d*a) : ℝ)/V = absNorm a/(V/absNorm d) := by
    rw [map_mul, Nat.cast_mul, div_div_eq_mul_div, mul_comm]
  simp_rw [hratio, ← mul_sub, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (norm_mu_le d)).trans
    (h _ _ _ _ _ _ (zero_lt_one.trans_le (norm_ge_one ⟨d,hd₀⟩)) hV hΞ hY hZ hL)

end Masullo.QRH.MeanSquare.General
