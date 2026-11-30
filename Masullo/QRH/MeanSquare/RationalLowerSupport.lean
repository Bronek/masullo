import Masullo.QRH.MeanSquare.RationalRankOne
import Mathlib.NumberTheory.LSeries.WeakPNT

/-! # Repeated columns with every index dividing its conductor -/

open NumberField Ideal Finset Filter
open scoped Topology

namespace Masullo.QRH.MeanSquare.Rational

/-- All nonempty exceptional parts are sent to the whole exceptional product. -/
def collapse (P s : ℕ) := if s = 1 then 1 else P

theorem collapseFamily (kr : PrimitiveKroneckerCharacters) {P : ℕ} (hs : Squarefree P) (ho : Odd P) :
    RealizesRadicands (modifiedRadicand P (collapse P)) := by
  apply finiteModificationFamily kr hs ho (collapse P) (by simp [collapse])
  · intro s _
    unfold collapse
    split <;> simp
  · intro s v hs hv _
    by_cases es : s = 1
    · simp [es, collapse]
    by_cases ev : v = 1
    · simp [ev, collapse]
    simp only [collapse, ite_eq_right es, ite_eq_right ev]
    constructor
    · intro h; exact (ev (h.symm.eq_one_of_dvd hv)).elim
    · intro h; exact (es (h.symm.eq_one_of_dvd hs)).elim

theorem dvd_collapse_conductor {P n : ℕ} (hP : P ≠ 0) (hn : Squarefree n) (ho : Odd n) :
    n ∣ discriminant (modifiedRadicand P (collapse P) n) := by
  have hs : smooth (4*P) n ∣ collapse P (smooth (4*P) n) := by
    unfold collapse
    split_ifs with h
    · rw [h]
    · exact smooth_dvd_of_odd hP hn ho
  have he : n ∣ modifiedRadicand P (collapse P) n := by
    simpa only [modifiedRadicand, split_parts _ hn.ne_zero] using
      (mul_dvd_mul_right hs (rough (4*P) n))
  unfold discriminant
  split
  · exact he
  · exact he.trans (dvd_mul_left ..)

private lemma collapse_divisor {P p : ℕ} (hp : p.Prime) (hd : p ∣ P) :
    modifiedRadicand P (collapse P) p = P := by
  have h := hd.trans (dvd_mul_left P 4)
  simp [modifiedRadicand, smooth_eq_self_of_dvd hp.ne_zero h, rough_eq_one_of_dvd hp.ne_zero h,
    collapse, hp.ne_one]

/-- An m-column block of one character of absolute value one on r rows requires
a squared sieve bound of at least r m. -/
theorem repeatedColumn_bound {ι κ : Type*} {rows : Finset ι} {cols : Finset κ}
    {H : ι → κ → ℂ} {B : ℝ} (h : SieveBound rows cols H B) (hn : cols.Nonempty)
    (value : ι → ℂ) (he : ∀ a ∈ rows, ∀ b ∈ cols, H a b = value a)
    (hu : ∀ a ∈ rows, ‖value a‖ = 1) : (rows.card : ℝ) * cols.card ≤ B := by
  have hz := h (fun _ => 1)
  have hr (a) (ha : a ∈ rows) : ‖∑ b ∈ cols, (1 : ℂ)*H a b‖^2 = (cols.card : ℝ)^2 := by
    rw [sum_congr rfl (g := fun _ => value a) (fun b hb => by rw [one_mul, he a ha b hb])]
    simp [nsmul_eq_mul, hu a ha]
  rw [sum_congr rfl hr] at hz
  simp only [sum_const, nsmul_eq_mul, norm_one, one_pow, mul_one] at hz
  exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hz)
    (Nat.cast_pos.mpr (card_pos.mpr hn) : (0 : ℝ) < cols.card)

def intervalPrimes (X : ℕ) := (2*X).primesLE \ X.primesLE

lemma mem_intervalPrimes {p X : ℕ} :
    p ∈ intervalPrimes X ↔ p.Prime ∧ X < p ∧ p ≤ 2*X := by
  simp [intervalPrimes, Nat.mem_primesLE]
  grind

/-- A consequence of the prime number theorem in Mathlib, with a fixed constant
sufficient for the two repeated-column examples. -/
theorem eventually_intervalPrimes :
    ∀ᶠ X : ℕ in atTop, (X : ℝ)/(4*Real.log X) ≤ (intervalPrimes X).card := by
  have h := Nat.isEquivalent_primeCounting
  have hlim := (Asymptotics.isEquivalent_iff_tendsto_one (by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact (div_pos (by linarith) (Real.log_pos hx)).ne') ).mp h
  have hI : Set.Ioo (7/8 : ℝ) (9/8) ∈ 𝓝 (1 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
  have h2 : Tendsto (fun n : ℕ => (2 : ℝ) * n) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hlim.eventually hI),
    h2.eventually (hlim.eventually hI), eventually_ge_atTop 16] with X hlo hhi hX
  have hx : (16 : ℝ) ≤ X := by exact_mod_cast hX
  have hx0 : (0 : ℝ) < X := by linarith
  have hl : 0 < Real.log X := Real.log_pos (by linarith)
  have hl2 : 0 < Real.log (2*(X : ℝ)) := Real.log_pos (by linarith)
  have hl4 : 4*Real.log 2 ≤ Real.log X := by
    calc _ = Real.log ((2:ℝ)^4) := by rw [Real.log_pow]; norm_num
         _ ≤ _ := Real.log_le_log (by positivity) (by norm_num; linarith)
  change (Nat.primeCounting ⌊(X : ℝ)⌋₊ : ℝ) / (X / Real.log X) ∈ Set.Ioo (7/8 : ℝ) (9/8) at hlo
  change (Nat.primeCounting ⌊2*(X : ℝ)⌋₊ : ℝ) / (2*X / Real.log (2*X)) ∈ Set.Ioo (7/8 : ℝ) (9/8) at hhi
  rw [Nat.floor_natCast] at hlo
  rw [show 2*(X : ℝ) = ((2*X : ℕ) : ℝ) by push_cast; rfl, Nat.floor_natCast] at hhi
  push_cast at hhi
  have ha := (div_lt_iff₀ (div_pos hx0 hl)).mp hlo.2
  have hb := (lt_div_iff₀ (div_pos (by linarith) hl2)).mp hhi.1
  have ha' : (X.primeCounting : ℝ)*Real.log X < 9/8*X := by
    field_simp at ha
    linarith
  have hb' : 7/8*(2*X) < ((2*X : ℕ).primeCounting : ℝ)*Real.log (2*X) := by
    field_simp at hb
    linarith
  have hle : X.primesLE ⊆ (2*X).primesLE := by
    intro p hp
    obtain ⟨h, hp⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨by omega, hp⟩
  rw [intervalPrimes, card_sdiff_of_subset hle, Nat.cast_sub (card_le_card hle),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting, div_le_iff₀ (by positivity)]
  rw [Real.log_mul (by norm_num) hx0.ne'] at hb'
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (2*X).primeCounting) (sub_nonneg.mpr hl4)]

/-- For all large X, lower conductor support permits a single character on all prime
columns in (X,2X]. Testing these columns on the rows through X costs X/log X
before the factor (4X²)^ε. -/
theorem lowerSupportCounterexample (kr : PrimitiveKroneckerCharacters) :
    ∀ᶠ X : ℕ in atTop, ∃ (χ : RatIdeal → RatIdeal →*₀ ℂ) (f : RatIdeal → RatIdeal),
      IsQuadraticHeckeFamily (ideal 4) χ f ∧
      (∀ b, Squarefree b → IsCoprime b (ideal 4) → b ∣ f b) ∧
      (∀ p ∈ intervalPrimes X, ∀ q ∈ intervalPrimes X, χ (ideal p) = χ (ideal q)) ∧
      ∀ ε C : ℝ, SieveBound (sieveIdeals (ideal 4) (2*X)) (sieveIdeals (ideal 4) (2*X))
        (fun a b => χ b a) (C*((2*(X : ℝ))*(2*X))^ε*(4*X)) →
        (X : ℝ)/(288*Real.log X) ≤ C*((2*(X : ℝ))*(2*X))^ε := by
  classical
  filter_upwards [eventually_intervalPrimes, eventually_ge_atTop 3] with X hcount hX
  let S := intervalPrimes X
  let P := ∏ p ∈ S, p
  have hx0 : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hpo (p) (hp : p ∈ S) := (mem_intervalPrimes.mp hp).1.odd_iff.mpr
    (hX.trans (mem_intervalPrimes.mp hp).2.1.le)
  have hP : Squarefree P := by
    apply squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes
        (mem_intervalPrimes.mp hp).1 (mem_intervalPrimes.mp hq).1).mpr hne)
    · exact fun p hp => (mem_intervalPrimes.mp hp).1.prime.squarefree
  obtain ⟨χ, hf, he, hsame⟩ := collapseFamily kr hP (Nat.coprime_two_right.mp
    (Nat.coprime_prod_left_iff.mpr fun p hp => Nat.coprime_two_right.mpr (hpo p hp)))
  have hrad {p : ℕ} (hp : p ∈ S) : modifiedRadicand P (collapse P) (absNorm (ideal p)) = P := by
    rw [norm_ideal]
    exact collapse_divisor (mem_intervalPrimes.mp hp).1 (dvd_prod_of_mem id hp)
  refine ⟨χ, _, hf, ?_, fun p hp q hq => hsame _ _ ((hrad hp).trans (hrad hq).symm), ?_⟩
  · intro b hb hc
    obtain ⟨k, hk⟩ := dvd_collapse_conductor hP.ne_zero (norm_squarefree.mp hb) (odd_norm hc)
    refine ⟨ideal k, ?_⟩
    apply (Function.LeftInverse.injective ideal_norm)
    simpa only [map_mul, norm_ideal] using hk
  intro ε C hbound
  let R := sieveIdeals (ideal 4) X
  let V := S.image ideal
  have hcol {p : ℕ} (hp : p ∈ S) : Squarefree (ideal p) ∧ IsCoprime (ideal p) (ideal 4) := by
    have ho := hpo p hp
    exact ⟨norm_squarefree.mpr (by simpa using (mem_intervalPrimes.mp hp).1.prime.squarefree),
      norm_coprime.mpr (by simpa only [norm_ideal, show 4=2^2 by decide] using
        (Nat.coprime_two_right.mpr ho).pow_right 2)⟩
  have hr : R ⊆ sieveIdeals (ideal 4) (2*X) := by
    intro a ha
    obtain ⟨hn, hs, hc⟩ := mem_rational_sieve ha
    exact mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr (Nat.le_floor (by
      exact_mod_cast (by omega : absNorm a ≤ 2*X))), hs, hc⟩
  have hv : V ⊆ sieveIdeals (ideal 4) (2*X) := by
    intro b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
    refine mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_, hcol hp⟩
    exact Nat.le_floor (by rw [norm_ideal]; exact_mod_cast (mem_intervalPrimes.mp hp).2.2)
  have cv : V.card = S.card := card_image_of_injective S (Function.LeftInverse.injective norm_ideal)
  have hn : V.Nonempty := card_pos.mp (by rw [cv]; exact_mod_cast
    (lt_of_lt_of_le (div_pos hx0 (by positivity)) hcount))
  let v (a : RatIdeal) : ℂ := (jacobiSym P (absNorm a) : ℤ)
  have row (a) (ha : a ∈ R) : ‖v a‖ = 1 := by
    obtain ⟨hax, hsa, hca⟩ := mem_rational_sieve ha
    have hcp : P.Coprime (absNorm a) := by
      apply Nat.coprime_prod_left_iff.mpr
      intro p hp
      exact (mem_intervalPrimes.mp hp).1.coprime_iff_not_dvd.mpr fun hd =>
        ((mem_intervalPrimes.mp hp).2.1.not_ge ((Nat.le_of_dvd
          (Nat.pos_of_ne_zero (norm_squarefree.mp hsa).ne_zero) hd).trans hax))
    rcases jacobiSym.eq_one_or_neg_one (a := (P : ℤ)) (by simpa using hcp.gcd_eq_one) with e | e <;> simp [v,e]
  have htest := repeatedColumn_bound (hbound.restrict hr hv) hn v (by
    intro a ha b hb
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hb
    rw [he _ (hcol hp).1 (hcol hp).2 _ (odd_norm (mem_rational_sieve ha).2.2), hrad hp]) row
  rw [cv] at htest
  have hlow := mul_le_mul (card_rational_sieveIdeals X) hcount (by positivity) (by positivity)
  change (X : ℝ)/18*(X/(4*Real.log X)) ≤ R.card * (S.card : ℝ) at hlow
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ hx0).mp
  have haux := (div_le_iff₀ hl).mp (show (X : ℝ)*X/Real.log X ≤
      (C * ((2*(X : ℝ))*(2*X))^ε * (4*X))*72 by
    calc _ = ((X : ℝ)/18 * (X/(4*Real.log X)))*72 := by ring
         _ ≤ _ := by linarith [hlow.trans htest])
  nlinarith

end Masullo.QRH.MeanSquare.Rational
