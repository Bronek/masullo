import Masullo.QRH.MeanSquare.General.FixedGcd
import Masullo.QRH.MeanSquare.General.KernelDifferences

/-! # The column-dependent secondary term at a fixed gcd -/

noncomputable section

open Classical NumberField Ideal Finset

namespace Masullo.QRH.MeanSquare.General.ErrorBlock

variable {K : Type} [Field K] [NumberField K]
local notation "𝓘" => Ideal (𝓞 K)
variable {s : Ideal (𝓞 K)} {H : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ}

variable (Q : ErrorBlock s H)

/-- The secondary kernel in the two column variables at one secondary ideal,
after absorbing the uniformiser signs in `v,v'`. Its logarithmic argument is
`log(√(N b N c)/P)` on the shell. -/
def coupled (R : DivisorRange) (c : 𝓘 → 𝓘 → ℂ) (f : 𝓘 → 𝓘 → ℝ → ℂ)
    (v v' : 𝓘 → ℂ) : ℂ :=
  ∑ a ∈ Q.rows, ∑ p ∈ coprimePairs s Q.P, ∑ d ∈ idealDivisors (p.1*p.2),
    v p.1 * v' p.2 * (H a p.1 * H a p.2) * mu d *
      (if R.contains (absNorm d) then c a d / absNorm d *
        f a d (columnLog Q.P (absNorm p.1) + columnLog Q.P (absNorm p.2)) else 0)

/-- The prefix mask for summation by parts in one column. -/
def prefixTest (w : 𝓘 → ℂ) (i : ℕ) (b : 𝓘) := if i ≤ absNorm b then w b else 0

lemma energy_prefix_le (w : 𝓘 → ℂ) (i : ℕ) : Q.energy (prefixTest w i) ≤ Q.energy w := by
  apply sum_le_sum
  intro b _
  unfold prefixTest
  split_ifs <;> simp

lemma coupled_eq (R : DivisorRange) (c : 𝓘 → 𝓘 → ℂ) (f : 𝓘 → 𝓘 → ℝ → ℂ)
    (v v' : 𝓘 → ℂ) :
    Q.coupled R c f v v' =
      ∑ i ∈ range (⌊2*Q.P⌋₊+1), ∑ j ∈ range (⌊2*Q.P⌋₊+1), Q.restricted R 1 1
        (fun a d => c a d * mixedDiff (f a d) (columnLog Q.P) i j)
        (prefixTest v i) (prefixTest v' j) := by
  let n := ⌊2*Q.P⌋₊
  let G := range (n+1) ×ˢ range (n+1)
  let term (ij : ℕ × ℕ) (a : 𝓘) (p : 𝓘 × 𝓘) (d : 𝓘) :=
    prefixTest v ij.1 p.1 * prefixTest v' ij.2 p.2 * (H a p.1 * H a p.2) *
      (mu d * (if R.contains (absNorm d) then c a d * mixedDiff (f a d) (columnLog Q.P)
        ij.1 ij.2 / (absNorm d : ℂ) else 0))
  have split (a : 𝓘) (p : 𝓘 × 𝓘) (hp : p ∈ coprimePairs s Q.P) (d : 𝓘) :
      v p.1 * v' p.2 * (H a p.1 * H a p.2) * mu d *
        (if R.contains (absNorm d) then c a d / absNorm d *
          f a d (columnLog Q.P (absNorm p.1) + columnLog Q.P (absNorm p.2)) else 0) =
      ∑ ij ∈ G, term ij a p d := by
    obtain ⟨hb,hc⟩ := mem_product.mp (mem_filter.mp hp).1
    have bounds b (hb : b ∈ shell s Q.P) : absNorm b ≤ n :=
      Nat.le_floor (((mem_shell Q.posP.le).mp hb).2.1)
    dsimp only [G]
    rw [sum_product]
    by_cases hr : R.contains (absNorm d)
    · rw [ite_eq_left hr, grid_expansion (f a d) (columnLog Q.P) (bounds _ hb) (bounds _ hc)]
      simp only [Finset.mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [term, prefixTest, ite_eq_left hr]
      split_ifs <;> simp_all
      ring
    · simp [term, hr]
  unfold coupled
  rw [show (∑ a ∈ Q.rows, ∑ p ∈ coprimePairs s Q.P, ∑ d ∈ idealDivisors (p.1*p.2),
      v p.1 * v' p.2 * (H a p.1 * H a p.2) * mu d *
        (if R.contains (absNorm d) then c a d / absNorm d *
          f a d (columnLog Q.P (absNorm p.1) + columnLog Q.P (absNorm p.2)) else 0)) =
      ∑ a ∈ Q.rows, ∑ p ∈ coprimePairs s Q.P, ∑ d ∈ idealDivisors (p.1*p.2),
        ∑ ij ∈ G, term ij a p d from sum_congr rfl fun a _ => sum_congr rfl fun p hp =>
          sum_congr rfl fun d _ => split a p hp d]
  simp_rw [Finset.sum_comm (t := G)]
  rw [Finset.sum_product]
  simp only [restricted, term, n, one_mul, pow_one, mul_sum]

/-- The mixed term needs two logarithmic derivatives on the interval sampled by the
columns. The summation-by-parts constant is independent of the number of column norms. -/
theorem coupled_le (hH : MultiplicativeEntries s H) (R : DivisorRange)
    (c : 𝓘 → 𝓘 → ℂ) (f : 𝓘 → 𝓘 → ℝ → ℂ) (v v' : 𝓘 → ℂ) {A U W : ℝ}
    (hA : 0 ≤ A) (hU : 0 ≤ U) (hW : 0 ≤ W)
    (hc : ∀ a ∈ Q.rows, ∀ d, R.contains (absNorm d) → ‖c a d‖ ≤ U)
    (hf : ∀ a ∈ Q.rows, ∀ d, R.contains (absNorm d) →
      ContDiff ℝ 2 (f a d) ∧ ‖f a d 0‖ ≤ A ∧
      (∀ y ∈ Set.Icc 0 (Real.log 2), ‖deriv (f a d) y‖ ≤ A) ∧
      ∀ y ∈ Set.Icc 0 (Real.log 2), ‖deriv (deriv (f a d)) y‖ ≤ A)
    (hm : ∀ i ∈ Q.scales, ∀ j ∈ Q.scales, R.meets 1 (divisorScale i j) →
      (√(divisorScale i j))⁻¹ * Q.geom i j ≤ W) :
    ‖Q.coupled R c f v v'‖ ≤ (1+Real.log 2/2)^2 *
      (Q.cost * U * A * W * √(Q.energy v) * √(Q.energy v')) := by
  let x := columnLog Q.P
  let n := ⌊2*Q.P⌋₊
  have hx := columnLog_mono Q.posP
  have hmass := gridMass_nonneg hx
  let Z := Q.cost * U * A * W * √(Q.energy v) * √(Q.energy v')
  have hZ : 0 ≤ Z := by dsimp [Z]; have := Q.cost_nonneg; positivity
  rw [Q.coupled_eq]
  refine (norm_sum_le _ _).trans ?_
  calc _ ≤ ∑ i ∈ range (n+1), ∑ j ∈ range (n+1), gridMass x i * gridMass x j * Z := by
         refine sum_le_sum fun i hi => (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
         have h := Q.restricted_le hH R zero_lt_one 1
           (fun a d => c a d * mixedDiff (f a d) x i j) (prefixTest v i) (prefixTest v' j)
           (A := U*(A*gridMass x i*gridMass x j)) (by have := hmass i; have := hmass j; positivity) hW (by
             intro a ha d hr
             rw [one_mul] at hr
             obtain ⟨h₀,h₁,h₂,h₃⟩ := hf a ha d hr
             rw [norm_mul]
             apply mul_le_mul (hc a ha d hr) _ (norm_nonneg _) hU
             apply norm_mixedDiff_le h₀ hx (columnLog_zero _) h₁ (L := Real.log 2 / 2)
             · simpa only [show 2*(Real.log 2/2) = Real.log 2 by ring] using h₂
             · simpa only [show 2*(Real.log 2/2) = Real.log 2 by ring] using h₃
             · exact columnLog_le Q.posP (Nat.le_of_lt_succ (mem_range.mp hi))
             · exact columnLog_le Q.posP (Nat.le_of_lt_succ (mem_range.mp hj))) (by
             intro i hi j hj h
             rw [pow_one, sqrt_div_scale (by unfold divisorScale; positivity)]
             exact hm i hi j hj h)
         refine h.trans ?_
         have := Q.cost_nonneg
         calc _ ≤ Q.cost * (U * (A * gridMass x i * gridMass x j)) * W *
                 √(Q.energy v) * √(Q.energy v') := by
                have := hmass i; have := hmass j
                gcongr <;> apply energy_prefix_le
              _ = _ := by dsimp only [Z]; ring
       _ = (x n - x 0 + 1)^2 * Z := by
         simp only [← sum_mul, ← mul_sum, sum_gridMass, sq]
       _ ≤ _ := by
         apply mul_le_mul_of_nonneg_right _ hZ
         apply pow_le_pow_left₀ (by have := hx (Nat.zero_le n); dsimp [x]; linarith)
         rw [show x 0 = 0 from columnLog_zero _, sub_zero]
         linarith [columnLog_le Q.posP (n := n) le_rfl]

end Masullo.QRH.MeanSquare.General.ErrorBlock
