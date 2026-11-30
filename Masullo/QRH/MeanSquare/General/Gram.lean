import Masullo.QRH.MeanSquare.General.Iteration

/-! # Smoothing and the diagonal and off-diagonal Gram estimates -/

noncomputable section

open Classical Finset ComplexConjugate

namespace Masullo.QRH.MeanSquare.General

/-- Opening the smoothed square before estimating distinct columns. -/
theorem smoothedGram {ι κ : Type*} (rows : Finset ι) (cols : Finset κ)
    (t : ι → ℝ) (H : ι → κ → ℂ) (z : κ → ℂ) :
    ((∑ a ∈ rows, t a * ‖∑ b ∈ cols, z b * H a b‖^2 : ℝ) : ℂ) =
      ∑ b ∈ cols, ∑ c ∈ cols, z b * star (z c) *
        ∑ a ∈ rows, (t a : ℂ) * (H a b * star (H a c)) := by
  have expand (a : ι) : ((‖∑ b ∈ cols, z b * H a b‖^2 : ℝ) : ℂ) =
      ∑ b ∈ cols, ∑ c ∈ cols, (z b * H a b) * (conj (z c) * conj (H a c)) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum]
    simp only [map_mul]
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, expand, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  rw [sum_comm]
  apply sum_congr rfl
  intro c _
  apply sum_congr rfl
  intro a _
  change _ = z b * conj (z c) * (↑(t a) * (H a b * conj (H a c)))
  ring

/-- A nonnegative row majorant, a diagonal bound D and an off-diagonal bound T
give the squared operator norm D + (#columns) T. -/
theorem sieveBound_of_gram {ι κ : Type*} {rows all : Finset ι} (sub : rows ⊆ all)
    (cols : Finset κ) (t : ι → ℝ) (H : ι → κ → ℂ) {D T : ℝ} (hT : 0 ≤ T)
    (nonneg : ∀ a ∈ all, 0 ≤ t a) (maj : ∀ a ∈ rows, 1 ≤ t a)
    (diag : ∀ b ∈ cols, ‖∑ a ∈ all, (t a : ℂ) * (H a b * star (H a b))‖ ≤ D)
    (off : ∀ b ∈ cols, ∀ c ∈ cols, b ≠ c →
      ‖∑ a ∈ all, (t a : ℂ) * (H a b * star (H a c))‖ ≤ T) :
    SieveBound rows cols H (D + cols.card*T) := by
  classical
  intro z
  let y (a : ι) := ‖∑ b ∈ cols, z b * H a b‖^2
  let G (b c : κ) := ∑ a ∈ all, (t a : ℂ)*(H a b*star (H a c))
  have hpos := sum_nonneg (s := all) fun a ha => mul_nonneg (nonneg a ha) (sq_nonneg _ :
    0 ≤ y a)
  change ∑ a ∈ rows, y a ≤ _
  calc _ ≤ ∑ a ∈ rows, t a*y a := sum_le_sum fun a ha => le_mul_of_one_le_left (sq_nonneg _) (maj a ha)
       _ ≤ ∑ a ∈ all, t a*y a := sum_le_sum_of_subset_of_nonneg sub (fun a ha _ => mul_nonneg (nonneg a ha) (sq_nonneg _))
       _ = ‖∑ b ∈ cols, ∑ c ∈ cols, z b * star (z c) * G b c‖ := by
         rw [← smoothedGram all cols t H z, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hpos]
       _ ≤ ∑ b ∈ cols, ∑ c ∈ cols, ‖z b * star (z c) * G b c‖ :=
         (norm_sum_le _ _).trans (sum_le_sum fun b _ => norm_sum_le _ _)
       _ ≤ ∑ b ∈ cols, ∑ c ∈ cols, ((if b = c then D*‖z b‖^2 else 0) + T*‖z b‖*‖z c‖) := by
         apply sum_le_sum
         intro b hb
         apply sum_le_sum
         intro c hc
         rw [norm_mul, norm_mul, norm_star]
         by_cases he : b = c
         · subst c
           rw [ite_eq_left rfl]
           calc ‖z b‖*‖z b‖*‖G b b‖ ≤ ‖z b‖*‖z b‖*D := by gcongr; exact diag b hb
                _ ≤ _ := by nlinarith [mul_nonneg hT (sq_nonneg ‖z b‖)]
         · rw [ite_eq_right he, zero_add]
           calc _ ≤ ‖z b‖*‖z c‖*T := by gcongr; exact off b hb c hc he
                _ = _ := by ring
       _ = D * (∑ b ∈ cols, ‖z b‖^2) + T*(∑ b ∈ cols, ‖z b‖)^2 := by
         simp_rw [sum_add_distrib, sum_ite_eq, ← mul_sum]
         rw [sum_congr rfl (fun b (hb : b ∈ cols) => ite_eq_left (t := D*‖z b‖^2) (e := 0) hb),
           ← mul_sum, ← sum_mul, ← mul_sum, sq, mul_assoc]
       _ ≤ (D + cols.card*T)*(∑ b ∈ cols, ‖z b‖^2) := by
         rw [add_mul]
         apply add_le_add_right
         calc _ ≤ T*(cols.card * ∑ b ∈ cols, ‖z b‖^2) := mul_le_mul_of_nonneg_left sq_sum_le_card_mul_sum_sq hT
              _ = _ := by ring

end Masullo.QRH.MeanSquare.General
