import Masullo.QRH.MeanSquare.RationalCharacter

/-! # An elementary lower bound for the number of odd squarefree integers -/

open Finset NumberField Ideal

namespace Masullo.QRH.MeanSquare.Rational

private def multiples (X d : ℕ) : Finset ℕ := (Ioc 0 (X/d)).image (d * ·)

private lemma mem_multiples {n X d : ℕ} (hn : 0 < n) (hX : n ≤ X) (hd : d ∣ n) :
    n ∈ multiples X d := by
  obtain ⟨k, rfl⟩ := hd
  have hd' : 0 < d := Nat.pos_of_mul_pos_right hn
  exact mem_image.mpr ⟨k, mem_Ioc.mpr ⟨Nat.pos_of_mul_pos_left hn,
    (Nat.le_div_iff_mul_le hd').mpr (by simpa [Nat.mul_comm] using hX)⟩, rfl⟩

private lemma card_multiples (X d : ℕ) : (multiples X d).card ≤ X/d :=
  card_image_le.trans_eq (by simp)

private lemma cast_div_le (X d : ℕ) (hd : 0 < d) : ((X/d : ℕ) : ℝ) ≤ X/d := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr hd)).mpr
  exact_mod_cast Nat.div_mul_le_self X d

/-- The positive integers up to X are covered by the odd squarefrees, the evens,
the multiples of 9, and the multiples of squares k² with k ≥ 4. The latter have
total size at most X/3 by telescoping 1/((k−1)k). -/
theorem card_odd_squarefree (X : ℕ) :
    (X : ℝ) / 18 ≤ (((Ioc 0 X).filter (fun n => Odd n ∧ Squarefree n)).card : ℝ) := by
  classical
  let good := (Ioc 0 X).filter (fun n => Odd n ∧ Squarefree n)
  let tail := (range X).biUnion fun j => multiples X ((j+4)^2)
  have cover : Ioc 0 X ⊆ ((good ∪ multiples X 2) ∪ multiples X 9) ∪ tail := by
    intro n hn
    obtain ⟨hn0, hnX⟩ := mem_Ioc.mp hn
    by_cases ho : Odd n
    · by_cases hs : Squarefree n
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hn, ho, hs⟩)))
      obtain ⟨p, hp, hd⟩ : ∃ p, Nat.Prime p ∧ p*p ∣ n := by
        simpa [Nat.squarefree_iff_prime_squarefree] using hs
      have hpX := Nat.le_of_dvd hn0 ((dvd_mul_right p p).trans hd)
      have hp2 := hp.two_le
      have hpne : p ≠ 2 := by
        rintro rfl
        exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr ((dvd_mul_right 2 2).trans hd))
      by_cases h3 : p = 3
      · subst p
        exact mem_union_left _ (mem_union_right _ (mem_multiples hn0 hnX hd))
      · apply mem_union_right _
        apply mem_biUnion.mpr
        refine ⟨p-4, mem_range.mpr (by omega), ?_⟩
        rw [show p-4+4 = p by omega, sq]
        exact mem_multiples hn0 hnX hd
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _
        (mem_multiples hn0 hnX (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp ho)))))
  have hc : X ≤ good.card + X/2 + X/9 + ∑ j ∈ range X, X/((j+4)^2) := by
    calc X = (Ioc 0 X).card := by simp
         _ ≤ _ := card_le_card cover
         _ ≤ _ := (card_union_le ..).trans (Nat.add_le_add
           ((card_union_le ..).trans (Nat.add_le_add ((card_union_le ..).trans
             (Nat.add_le_add_left (card_multiples X 2) _)) (card_multiples X 9)))
           (card_biUnion_le.trans (sum_le_sum fun j _ => card_multiples X _)))
  have bound : (∑ j ∈ range X, ((X/((j+4)^2) : ℕ) : ℝ)) ≤ X/3 - X/((X : ℝ)+3) := by
    have tel := sum_range_sub' (fun j => (X : ℝ)/((j : ℝ)+3)) X
    simp only [Nat.cast_zero, zero_add] at tel
    rw [← tel]
    apply sum_le_sum
    intro j _
    apply (cast_div_le X ((j+4)^2) (by positivity)).trans
    push_cast
    have hj : (0 : ℝ) < j+3 := by positivity
    have hk : (0 : ℝ) < j+4 := by positivity
    field_simp
    nlinarith [Nat.cast_nonneg (α := ℝ) X]
  have hc' : (X : ℝ) ≤ good.card + ((X/2 : ℕ) : ℝ) + ((X/9 : ℕ) : ℝ) +
      ∑ j ∈ range X, ((X/((j+4)^2) : ℕ) : ℝ) := by exact_mod_cast hc
  change _ ≤ (good.card : ℝ)
  linarith [cast_div_le X 2 (by decide), cast_div_le X 9 (by decide),
    show (0 : ℝ) ≤ X/((X : ℝ)+3) by positivity]

/-- Removing the multiples of two primes at least 72 still leaves Y/36 rows. -/
theorem card_avoiding_two (Y p q : ℕ) (hp : 72 ≤ p) (hq : 72 ≤ q) :
    (Y : ℝ)/36 ≤ (((Ioc 0 Y).filter (fun n => Odd n ∧ Squarefree n ∧ ¬p ∣ n ∧ ¬q ∣ n)).card : ℝ) := by
  classical
  let good := (Ioc 0 Y).filter (fun n => Odd n ∧ Squarefree n)
  let rows := (Ioc 0 Y).filter (fun n => Odd n ∧ Squarefree n ∧ ¬p ∣ n ∧ ¬q ∣ n)
  have h : good ⊆ (rows ∪ multiples Y p) ∪ multiples Y q := by
    intro n hn
    obtain ⟨hi, ho, hs⟩ := mem_filter.mp hn
    obtain ⟨hn, hy⟩ := mem_Ioc.mp hi
    by_cases hq : q ∣ n
    · exact mem_union_right _ (mem_multiples hn hy hq)
    by_cases hp : p ∣ n
    · exact mem_union_left _ (mem_union_right _ (mem_multiples hn hy hp))
    exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi, ho, hs, hp, hq⟩))
  have he : good.card ≤ rows.card + Y/p + Y/q :=
    (card_le_card h).trans ((card_union_le ..).trans (Nat.add_le_add
      ((card_union_le ..).trans (Nat.add_le_add_left (card_multiples Y p) _)) (card_multiples Y q)))
  have divBound (k) (hk : 72 ≤ k) : ((Y/k : ℕ) : ℝ) ≤ Y/72 :=
    (cast_div_le Y k (by omega)).trans (by gcongr; exact_mod_cast hk)
  have he' : (good.card : ℝ) ≤ rows.card + ((Y/p : ℕ) : ℝ) + ((Y/q : ℕ) : ℝ) := by exact_mod_cast he
  change _ ≤ (rows.card : ℝ)
  linarith [show (Y : ℝ)/18 ≤ good.card from card_odd_squarefree Y, divBound p hp, divBound q hq]

/-- The same count for the actual ideal indices of Definition 1. -/
theorem card_rational_sieveIdeals (X : ℕ) :
    (X : ℝ)/18 ≤ (sieveIdeals (ideal 4) X).card := by
  apply (card_odd_squarefree X).trans
  exact_mod_cast Finset.card_le_card_of_injOn ideal (t := sieveIdeals (ideal 4) X)
    (by
      intro n hn
      obtain ⟨hn, ho, hs⟩ := mem_filter.mp hn
      change ideal n ∈ sieveIdeals (ideal 4) (X : ℝ)
      simp only [sieveIdeals, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
        Nat.floor_natCast, norm_ideal, norm_squarefree, norm_coprime]
      exact ⟨(mem_Ioc.mp hn).2, hs, (by simpa [show 4 = 2^2 by decide] using
        (Nat.coprime_two_right.mpr ho).pow_right 2)⟩)
    ((Function.LeftInverse.injective norm_ideal).injOn)

end Masullo.QRH.MeanSquare.Rational
