import Mathlib

/-! # Separating two logarithmic column variables by summation by parts -/

noncomputable section

open Finset Set

namespace Masullo.QRH.MeanSquare.General

/-- Backward difference on a finite grid, with the first value as its boundary term. -/
def gridDiff {G : Type*} [AddCommGroup G] (g : ℕ → G) : ℕ → G
  | 0 => g 0
  | i+1 => g (i+1) - g i

lemma sum_gridDiff {G : Type*} [AddCommGroup G] (g : ℕ → G) (n : ℕ) :
    ∑ i ∈ range (n+1), gridDiff g i = g n := by
  rw [sum_range_succ']
  simp only [gridDiff, sum_range_sub, sub_add_cancel]

lemma sum_prefix {G : Type*} [AddCommMonoid G] (g : ℕ → G) {m n : ℕ} (hm : m ≤ n) :
    ∑ i ∈ range (n+1), (if i ≤ m then g i else 0) = ∑ i ∈ range (m+1), g i := by
  rw [← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

/-- Mixed backward difference of the log kernel at a pair of grid points. -/
def mixedDiff (f : ℝ → ℂ) (x : ℕ → ℝ) (i j : ℕ) :=
  gridDiff (fun k => gridDiff (fun l => f (x k + x l)) j) i

lemma grid_expansion (f : ℝ → ℂ) (x : ℕ → ℝ) {b c n : ℕ} (hb : b ≤ n) (hc : c ≤ n) :
    f (x b + x c) = ∑ i ∈ range (n+1), ∑ j ∈ range (n+1),
      if i ≤ b ∧ j ≤ c then mixedDiff f x i j else 0 := by
  have h (i j) : (if i ≤ b ∧ j ≤ c then mixedDiff f x i j else 0) =
      (if j ≤ c then (if i ≤ b then mixedDiff f x i j else 0) else 0) := by
    split_ifs <;> simp_all
  simp only [h, sum_prefix _ hc]
  rw [Finset.sum_comm]
  simp only [sum_prefix _ hb, mixedDiff, sum_gridDiff]

/-- Nonnegative mass of a grid point in the variation estimate. -/
def gridMass (x : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1
  | i+1 => x (i+1) - x i

lemma gridMass_nonneg {x : ℕ → ℝ} (hx : Monotone x) (i : ℕ) : 0 ≤ gridMass x i := by
  cases i with
  | zero => exact zero_le_one
  | succ i => exact sub_nonneg.mpr (hx (Nat.le_succ i))

lemma sum_gridMass (x : ℕ → ℝ) (n : ℕ) : ∑ i ∈ range (n+1), gridMass x i = x n - x 0 + 1 := by
  rw [sum_range_succ']
  simp only [gridMass, sum_range_sub]

/-- The first two derivatives control the total variation of the mixed differences.
This works on the positive interval at the actual row scale, including mixed signature. -/
theorem norm_mixedDiff_le {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    {A L : ℝ} {x : ℕ → ℝ} (hx : Monotone x) (x₀ : x 0 = 0)
    (hf₀ : ‖f 0‖ ≤ A)
    (hf₁ : ∀ y ∈ Icc 0 (2*L), ‖deriv f y‖ ≤ A)
    (hf₂ : ∀ y ∈ Icc 0 (2*L), ‖deriv (deriv f) y‖ ≤ A)
    {i j : ℕ} (hi : x i ≤ L) (hj : x j ≤ L) :
    ‖mixedDiff f x i j‖ ≤ A * gridMass x i * gridMass x j := by
  have pos (n : ℕ) : 0 ≤ x n := x₀ ▸ hx (Nat.zero_le n)
  have df := hf.differentiable (by norm_num)
  have hdf : ContDiff ℝ 1 (deriv f) := ContDiff.deriv' (n := 1) hf
  have ddf := hdf.differentiable (by norm_num)
  have increment {g : ℝ → ℂ} (dg : Differentiable ℝ g) {p q C : ℝ} (hp : p ≤ q)
      (h : ∀ t ∈ Icc p q, ‖deriv g t‖ ≤ C) : ‖g q - g p‖ ≤ C*(q-p) := by
    have := (convex_Icc p q).norm_image_sub_le_of_norm_deriv_le (fun t _ => dg t) h
      (left_mem_Icc.mpr hp) (right_mem_Icc.mpr hp)
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hp)] using this
  cases i with
  | zero =>
    cases j with
    | zero => simpa [mixedDiff, gridDiff, gridMass, x₀] using hf₀
    | succ j =>
      simp only [mixedDiff, gridDiff, gridMass, x₀, zero_add, mul_one]
      exact increment df (hx (Nat.le_succ j)) fun t ht => hf₁ t ⟨(pos j).trans ht.1, by
        linarith [ht.2, pos (j+1)]⟩
  | succ i =>
    cases j with
    | zero =>
      simp only [mixedDiff, gridDiff, gridMass, x₀, add_zero, mul_one]
      exact increment df (hx (Nat.le_succ i)) fun t ht => hf₁ t ⟨(pos i).trans ht.1, by
        linarith [ht.2, pos (i+1)]⟩
    | succ j =>
      let g t := f (t+x (j+1)) - f (t+x j)
      have hg (t : ℝ) : HasDerivAt g (deriv f (t+x (j+1)) - deriv f (t+x j)) t := by
        exact ((df _).hasDerivAt.comp_add_const t _).sub ((df _).hasDerivAt.comp_add_const t _)
      have h := increment (fun t => (hg t).differentiableAt) (hx (Nat.le_succ i)) (C := A*(x (j+1)-x j)) (by
        intro t ht
        rw [(hg t).deriv]
        have h' := increment ddf (add_le_add_right (hx (Nat.le_succ j)) t)
          (fun z hz => hf₂ z ⟨by linarith [hz.1, ht.1, pos i, pos j], by linarith [hz.2, ht.2]⟩)
        convert h' using 2
        ring)
      exact h.trans_eq (by unfold gridMass; ring)

/-- Logarithmic half-norm of a column. Clipping at one defines the grid below the shell. -/
def columnLog (P : ℝ) (n : ℕ) := Real.log (max 1 ((n:ℝ)/P)) / 2

lemma columnLog_mono {P : ℝ} (hP : 0 < P) : Monotone (columnLog P) := by
  intro i j hij
  unfold columnLog
  gcongr

lemma columnLog_zero (P : ℝ) : columnLog P 0 = 0 := by simp [columnLog]

lemma columnLog_le {P : ℝ} (hP : 0 < P) {n : ℕ} (hn : n ≤ ⌊2*P⌋₊) :
    columnLog P n ≤ Real.log 2 / 2 := by
  unfold columnLog
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))
  apply max_le (by norm_num)
  rw [div_le_iff₀ hP]
  exact (Nat.le_floor_iff (by positivity)).mp hn

end Masullo.QRH.MeanSquare.General
