import Masullo.QRH.MeanSquare.RationalLowerSupport
import Masullo.QRH.MeanSquare.RationalPrimeExchange

/-! # Ordinary prime columns with repeated composite columns -/

open NumberField Ideal Finset Filter
namespace Masullo.QRH.MeanSquare.Rational

private def keepPrime (s : ℕ) := if s.Prime then s else 1

private lemma keepPrime_dvd (s : ℕ) : keepPrime s ∣ s := by
  unfold keepPrime
  split <;> simp

private lemma eventually_few_primes :
    ∀ᶠ X : ℕ in atTop, (X.primeCounting : ℝ) ≤ X/36 := by
  have h := Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1)
  have hl := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_gt_atTop
    (36*(Real.log 4 + 1))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h, hl, eventually_ge_atTop 2] with X h hl hx
  rw [Nat.floor_natCast] at h
  change 36*(Real.log 4 + 1) < Real.log X at hl
  have hpos := Real.log_pos (by exact_mod_cast (by omega : 1 < X) : (1 : ℝ) < X)
  apply h.trans
  rw [div_le_iff₀ hpos]
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) X) (sub_nonneg.mpr hl.le)]

/-- Every odd prime column has its ordinary conductor and Jacobi values.
Deleting the smooth part at composite indices still forces the constant to grow. -/
theorem ordinaryPrimeColumnsCounterexample (kr : PrimitiveKroneckerCharacters) :
    ∀ᶠ X : ℕ in atTop, ∃ (χ : RatIdeal → RatIdeal →*₀ ℂ) (f : RatIdeal → RatIdeal),
      IsQuadraticHeckeFamily (ideal 4) χ f ∧
      (∀ b, Squarefree b → absNorm (f b) ∣ 4*absNorm b) ∧
      (∀ p : ℕ, p.Prime → Odd p → f (ideal p) = ideal (discriminant p) ∧
        ∀ a, Odd (absNorm a) → χ (ideal p) a = (jacobiSym p (absNorm a) : ℤ)) ∧
      ∀ ε C : ℝ, SieveBound (sieveIdeals (ideal 4) X) (sieveIdeals (ideal 4) X)
        (fun a b => χ b a) (C*((X : ℝ)*X)^ε*(2*X)) →
        (X : ℝ)/1296 ≤ C*((X : ℝ)*X)^ε := by
  classical
  filter_upwards [eventually_few_primes, eventually_gt_atTop 0] with X hπ hX
  let S := X.primesLE.filter Odd
  let P := ∏ p ∈ S, p
  let rad := modifiedRadicand P keepPrime
  have prime (p) (hp : p ∈ S) := (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hP : Squarefree P := product_squarefree prime
  have ho : Odd P := Nat.coprime_two_right.mp (Nat.coprime_prod_left_iff.mpr
    (fun p hp => Nat.coprime_two_right.mpr (mem_filter.mp hp).2))
  obtain ⟨χ, hf, he, _⟩ := finiteModificationFamily kr hP ho keepPrime (by simp [keepPrime])
    (fun s hs => (keepPrime_dvd s).trans hs)
    (fun s v _ _ h => iff_of_true (h.of_dvd_left (keepPrime_dvd s)) (h.symm.of_dvd_left (keepPrime_dvd v)))
  have hpRad (p : ℕ) (hp : p.Prime) : rad p = p := by
    have h := (Nat.dvd_prime hp).mp (smooth_dvd_index (4*P) p)
    have eq : keepPrime (smooth (4*P) p) = smooth (4*P) p := by
      rcases h with e | e <;> simp [e, keepPrime, hp]
    exact (congrArg (· * rough (4*P) p) eq).trans (split_parts _ hp.ne_zero)
  refine ⟨χ, _, hf, ?_, ?_, ?_⟩
  · intro b hb
    have d : rad (absNorm b) ∣ absNorm b := by
      simpa only [rad, modifiedRadicand, split_parts _ (norm_squarefree.mp hb).ne_zero] using
        (mul_dvd_mul_right (keepPrime_dvd (smooth (4*P) (absNorm b))) (rough (4*P) (absNorm b)))
    change absNorm (ideal (discriminant (rad (absNorm b)))) ∣ _
    rw [norm_ideal]
    unfold discriminant
    split
    · exact d.trans (dvd_mul_left ..)
    · exact Nat.mul_dvd_mul_left 4 d
  · intro p hp ho
    have hb : Squarefree (ideal p) := norm_squarefree.mpr (by simpa using hp.prime.squarefree)
    have hc : IsCoprime (ideal p) (ideal 4) := norm_coprime.mpr (by
      simpa only [norm_ideal, show 4=2^2 by decide] using (Nat.coprime_two_right.mpr ho).pow_right 2)
    constructor
    · change ideal (discriminant (rad (absNorm (ideal p)))) = _
      rw [norm_ideal, hpRad p hp]
    · intro a ha
      rw [he _ hb hc _ ha, norm_ideal, show modifiedRadicand P keepPrime p = p from hpRad p hp]
  intro ε C h
  let rows := sieveIdeals (ideal 4) X
  let cols := rows.filter (fun b => ¬ (absNorm b).Prime)
  have hdvd {b : RatIdeal} (hb : b ∈ rows) : absNorm b ∣ P := by
    obtain ⟨hle, hs, hc⟩ := mem_rational_sieve hb
    have hsf := norm_squarefree.mp hs
    rw [← Nat.prod_primeFactors_of_squarefree hsf, Nat.prod_primeFactors_dvd_iff hP.ne_zero]
    rw [show P.primeFactors = S from Nat.primeFactors_prod prime]
    intro p h
    have hp := Nat.mem_primeFactors.mp h
    exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hsf.ne_zero) hp.2.1).trans hle, hp.1⟩,
      (odd_norm hc).of_dvd_nat hp.2.1⟩
  have cover : rows ⊆ cols ∪ X.primesLE.image ideal := by
    intro b hb
    by_cases hp : (absNorm b).Prime
    · exact mem_union_right _ (mem_image.mpr ⟨absNorm b, Nat.mem_primesLE.mpr
        ⟨(mem_rational_sieve hb).1, hp⟩, ideal_norm b⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨hb, hp⟩)
  have hcnt := (card_le_card cover).trans ((card_union_le ..).trans
    (Nat.add_le_add_left card_image_le _))
  rw [Nat.primesLE_card_eq_primeCounting] at hcnt
  have hh : (rows.card : ℝ) ≤ cols.card + X.primeCounting := by exact_mod_cast hcnt
  have hr : (X : ℝ)/18 ≤ rows.card := card_rational_sieveIdeals X
  have hc : (X : ℝ)/36 ≤ cols.card := by linarith
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have hn : cols.Nonempty := card_pos.mp (by exact_mod_cast (by linarith : (0 : ℝ) < cols.card))
  have test := repeatedColumn_bound (h.restrict Subset.rfl (filter_subset _ _)) hn (fun _ => 1)
    (by
      intro a ha b hb
      obtain ⟨hb, hp⟩ := mem_filter.mp hb
      obtain ⟨_, hs, hc⟩ := mem_rational_sieve hb
      have hne := (norm_squarefree.mp hs).ne_zero
      have hd := (hdvd hb).trans (dvd_mul_left P 4)
      rw [he _ hs hc _ (odd_norm (mem_rational_sieve ha).2.2)]
      simp [modifiedRadicand, smooth_eq_self_of_dvd hne hd, rough_eq_one_of_dvd hne hd, keepPrime, hp])
    (by simp)
  have hle := (mul_le_mul hr hc (by positivity) (by positivity)).trans test
  apply (mul_le_mul_iff_left₀ hx).mp
  nlinarith

end Masullo.QRH.MeanSquare.Rational
