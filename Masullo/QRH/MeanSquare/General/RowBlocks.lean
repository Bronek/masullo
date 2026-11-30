import Masullo.QRH.MeanSquare.General.PairExpansion

/-! # Dyadic rows and the column-independent thresholds of the five errors -/

noncomputable section
open Classical NumberField Ideal Finset

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)

def rowBlock (s : 𝓘) (K : ℝ) (j : ℕ) := (sieveIdeals s K).filter (fun a => (absNorm a).log2 = j)

def rowSize (a : 𝓘) : ℝ := 2^(absNorm a).log2

lemma rowSize_bounds {a : 𝓘} (ha : a ≠ 0) :
    1 ≤ rowSize a ∧ rowSize a ≤ absNorm a ∧ (absNorm a : ℝ) ≤ 2*rowSize a := by
  have hn := absNorm_eq_zero_iff.not.mpr ha
  have h := @Nat.lt_log2_self (absNorm a)
  rw [pow_succ'] at h
  unfold rowSize
  exact ⟨one_le_pow₀ (by norm_num),by exact_mod_cast Nat.log2_self_le hn,by exact_mod_cast h.le⟩

/-- The half-open blocks [2ʲ,2ʲ⁺¹) partition every full cutoff, including the unit. -/
theorem sum_rowBlocks {M : Type*} [AddCommMonoid M] (s : 𝓘) {K : ℝ} (hK : 0 ≤ K) (f : 𝓘 → M) :
    (∑ j ∈ range (Nat.size ⌊K⌋₊), ∑ a ∈ rowBlock s K j, f a) = ∑ a ∈ sieveIdeals s K, f a := by
  apply sum_fiberwise_of_maps_to
  intro a ha
  obtain ⟨hn,hs,-⟩ := (mem_cutoff hK).mp ha
  exact mem_range.mpr (Nat.lt_size.mpr ((Nat.log2_self_le (absNorm_eq_zero_iff.not.mpr hs.ne_zero)).trans (Nat.le_floor hn)))

lemma rowBlock_subset (s : 𝓘) {K : ℝ} (hK : 0 ≤ K) (j : ℕ) :
    rowBlock s K j ⊆ sieveIdeals s (2*2^j) := by
  intro a ha
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  obtain ⟨_,hs,hg⟩ := (mem_cutoff hK).mp ha
  refine (mem_cutoff (by positivity)).mpr ⟨?_,hs,hg⟩
  simpa only [rowSize,he] using (rowSize_bounds hs.ne_zero).2.2

lemma rowBlock_lower (s : 𝓘) {K : ℝ} (hK : 0 ≤ K) {j : ℕ} {a : 𝓘} (ha : a ∈ rowBlock s K j) :
    (2:ℝ)^j ≤ absNorm a := by
  obtain ⟨ha,he⟩ := mem_filter.mp ha
  simpa only [rowSize,he] using (rowSize_bounds ((mem_cutoff hK).mp ha).2.1.ne_zero).2.1

/-- V₀ as a function of the row scale, common to all pairs in the block. -/
def rowScale (dual : Bool) (P M E B : ℝ) : ℝ :=
  if dual then P*√(E/(B*M)) else √(M/B)

def lowerThreshold (s : 𝓘) (dual : Bool) (P M E Ξ : ℝ) (_d a : 𝓘) : ℝ :=
  ErrorBlock.FixedGcdData.lambda (s := s) * rowScale dual P M E (rowSize a) / Ξ

def upperThreshold (dual : Bool) (P M E Ξ : ℝ) (_d a : 𝓘) : ℝ :=
  2*rowScale dual P M E (rowSize a)*Ξ

def secondaryCutoff (s : 𝓘) (Ξ : ℝ) : ℝ := ⌈4*Ξ^2/(ErrorBlock.FixedGcdData.lambda (s := s))^2⌉₊

private theorem scaleBounds {X r G A B : ℝ} (hr : 0 < r) (hG : 1 ≤ G) (hB : 0 < B)
    (hA : B ≤ A) (hA' : A ≤ 2*G*B) (hX : r ≤ X) (hX' : X ≤ 4*r) :
    let ell := (√(2*G))⁻¹
    ell*√(r/B) ≤ √(X/A) ∧ √(X/A) ≤ 2*√(r/B) := by
  have hA₀ := hB.trans_le hA
  have hG₀ : 0 < 2*G := by linarith
  constructor
  · rw [← div_eq_inv_mul, ← Real.sqrt_div (div_nonneg hr.le hB.le)]
    apply Real.sqrt_le_sqrt
    rw [div_div,div_le_div_iff₀ (by positivity) hA₀]
    calc r*A ≤ r*(2*G*B) := by gcongr
         _ ≤ X*(B*(2*G)) := by rw [mul_comm B]; gcongr
  · have hroot : 2*√(r/B) = √((4*r)/B) := by
      rw [mul_div_assoc,Real.sqrt_mul (by norm_num)]; norm_num
    rw [hroot]
    exact Real.sqrt_le_sqrt (div_le_div₀ (by positivity) hX' hB hA)

private lemma cutoffs_valid {V V₀ ell Ξ : ℝ} (hV : 0 < V) (hV₀ : 0 < V₀)
    (hl : 0 < ell) (hl' : ell ≤ 1) (hΞ : 1 ≤ Ξ) (ht : ell*V₀ ≤ V) (hz : V ≤ 2*V₀) :
    ell*V₀/Ξ*Ξ ≤ V ∧ V*Ξ ≤ 2*V₀*Ξ ∧ Ξ*(2*V₀*Ξ) ≤ (⌈4*Ξ^2/ell^2⌉₊ : ℝ)*V := by
  have hΞ₀ := zero_lt_one.trans_le hΞ
  refine ⟨by rwa [div_mul_cancel₀ _ hΞ₀.ne'],by gcongr,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hV.le)
  calc Ξ*(2*V₀*Ξ) ≤ (4*Ξ^2/ell^2)*(ell*V₀) := by
         field_simp
         nlinarith [mul_le_mul_of_nonneg_right hl' (show 0 ≤ 2*(Ξ^2*V₀) by positivity)]
       _ ≤ _ := by gcongr

/-- For actual column norms in the P-shell and every bad divisor d, the
threshold conditions of the two square truncations hold simultaneously. -/
theorem headRanges_of_shell {s : 𝓘} (hs : Squarefree s) (dual : Bool)
    {P M E F K Ξ : ℝ} (hP : 0 < P) (hM : 0 < M) (hE : 0 < E)
    (hF : P^2 ≤ F) (hF' : F ≤ 4*P^2) (hK : 0 ≤ K) (hΞ : 1 ≤ Ξ) :
    HeadRanges s (if dual then E*F/M else M) K Ξ (secondaryCutoff s Ξ)
      (lowerThreshold s dual P M E Ξ) (upperThreshold dual P M E Ξ) := by
  intro d hd a ha
  have hS : 1 ≤ (absNorm s : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr hs.ne_zero)
  have hd' := (mem_idealDivisors hs.ne_zero).mp hd
  have hd₁ : 1 ≤ (absNorm d : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr (ne_zero_of_dvd_ne_zero hs.ne_zero hd'))
  have hdS : (absNorm d : ℝ) ≤ absNorm s := by
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hs.ne_zero)) (map_dvd absNorm hd')
  obtain ⟨hB,ha₁,ha₂⟩ := rowSize_bounds ((mem_cutoff hK).mp ha).2.1.ne_zero
  have hA : rowSize a ≤ (absNorm (d*a) : ℝ) := by rw [map_mul,Nat.cast_mul]; exact ha₁.trans (le_mul_of_one_le_left (by positivity) hd₁)
  have hA' : (absNorm (d*a) : ℝ) ≤ 2*(absNorm s : ℝ)*rowSize a := by
    rw [map_mul,Nat.cast_mul,mul_assoc,mul_left_comm]
    exact mul_le_mul hdS ha₂ (by positivity) (by positivity)
  let l := ErrorBlock.FixedGcdData.lambda (s := s)
  have hl : 0 < l := by dsimp [l,ErrorBlock.FixedGcdData.lambda]; positivity
  have hl' : l ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
  have hB₀ := zero_lt_one.trans_le hB
  have hA₀ := hB₀.trans_le hA
  have hF₀ := (sq_pos_of_pos hP).trans_le hF
  let X := if dual then E*F/M else M
  let r := if dual then E*P^2/M else M
  have hr : 0 < r := by cases dual <;> dsimp [r] <;> positivity
  have hX : r ≤ X := by cases dual <;> dsimp [X,r] <;> gcongr
  have hX' : X ≤ 4*r := by
    cases dual <;> dsimp [X,r]
    · linarith
    · rw [← mul_div_assoc, mul_left_comm 4, mul_div_assoc, mul_div_assoc]
      gcongr
  have eqscale : rowScale dual P M E (rowSize a) = √(r/rowSize a) := by
    cases dual <;> simp only [r,rowScale,Bool.false_eq_true,↓reduceIte]
    rw [show E*P^2/M/rowSize a = P^2*(E/(rowSize a*M)) by ring,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hP.le]
  obtain ⟨h₁,h₂⟩ := scaleBounds hr hS hB₀ hA hA' hX hX'
  dsimp only [lowerThreshold, upperThreshold,secondaryCutoff]
  rw [eqscale]
  exact ⟨Real.sqrt_pos.mpr (div_pos (hr.trans_le hX) hA₀),cutoffs_valid
    (Real.sqrt_pos.mpr (div_pos (hr.trans_le hX) hA₀)) (Real.sqrt_pos.mpr (div_pos hr hB₀)) hl hl' hΞ h₁ h₂⟩

end Masullo.QRH.MeanSquare.General
