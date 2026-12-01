import Masullo.QRH.MeanSquare.General.RowEnlargement
import Masullo.QRH.MeanSquare.SieveIteration

/-!
# Row enlargement for the Eisenstein family

This file proves `RowEnlargement`, after Heath-Brown, *A mean value estimate for real character
sums*, Acta Arith. 72 (1995), §3, Lemma 9. See the row enlargement after
[§5, (16)](../../../docs/gl-sieve/report.md#eq-16) for the number-field argument. Let `B₁` be the least bound for the rows of norm in
`(X, 2X]`. Split these rows at `3X/2`. For rows in `(X, 3X/2]` take prime ideals `P` of norm in
`(T, 4T/3]`, for rows in `(3X/2, 2X]` of norm in `(2T/3, 8T/9]`; then `N(Pa) ∈ (TX, 2TX]`.
For a fixed `P`, the identity `z_b χ_b(a) = (z_b χ_b(P)) χ_b(Pa) + 1_{P ∣ b} z_b χ_b(a)` moves
the rows prime to `P` to the large shell, charges the columns divisible by `P` to `B₁`, and
leaves the rows divisible by `P` with their own energy. An ideal of norm at most `2XN` has at
most `2 log(2XN) / log T` of these prime factors, and there are `≫ T / log T` such primes by
the prime number theorem in arithmetic progressions for `p ≡ 1 [MOD 3]`. Averaging over the
primes, the losses are at most `B₁ / 4` for each half once `T ≥ 504 log(2XN)`, so
`B₁ ≤ 4B + B₁ / 2`.
-/

noncomputable section

open NumberField Ideal Filter

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

/-! ### Prime supply -/

/-- For large `y` the interval `(y, 4y/3]` contains at least `y / (14 log y)` primes
`p ≡ 1 [MOD 3]`. -/
private lemma eventually_card_split_primes_Ioc :
    ∀ᶠ y : ℝ in atTop, y / (14 * Real.log y) ≤
      ((Finset.Ioc ⌊y⌋₊ ⌊4 / 3 * y⌋₊).filter fun p => p.Prime ∧ p ≡ 1 [MOD 3]).card := by
  have ht := Nat.tendsto_card_prime_modEq_mul_log_div_atTop (q := 3) (a := 1)
    (Nat.coprime_one_left 3)
  have hφ : ((Nat.totient 3 : ℕ) : ℝ)⁻¹ = 1 / 2 := by
    rw [Nat.totient_prime Nat.prime_three]; norm_num
  rw [hφ] at ht
  have hI : ∀ᶠ x in nhds (1 / 2 : ℝ), x ∈ Set.Ioo (19 / 40 : ℝ) (21 / 40) :=
    Ioo_mem_nhds (by norm_num) (by norm_num)
  have h43 : Tendsto (fun y : ℝ => 4 / 3 * y) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  filter_upwards [ht.eventually hI, h43.eventually (ht.eventually hI),
    Real.tendsto_log_atTop.eventually_ge_atTop (20 * Real.log (4 / 3)),
    eventually_gt_atTop 1] with y hy hy' hlog hy1
  have hy0 : 0 < y := by linarith
  have hL : 0 < Real.log y := Real.log_pos hy1
  set Q : ℕ → Prop := fun p => p.Prime ∧ p ≡ 1 [MOD 3]
  set A : ℕ := ((Finset.Ioc 0 ⌊4 / 3 * y⌋₊).filter Q).card
  set Bc : ℕ := ((Finset.Ioc 0 ⌊y⌋₊).filter Q).card
  set G : ℕ := ((Finset.Ioc ⌊y⌋₊ ⌊4 / 3 * y⌋₊).filter Q).card
  have hAB : A ≤ Bc + G := by
    refine (Finset.card_le_card fun p hp => ?_).trans (Finset.card_union_le _ _)
    simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_union] at hp ⊢
    by_cases h : p ≤ ⌊y⌋₊
    · exact Or.inl ⟨⟨hp.1.1, h⟩, hp.2⟩
    · exact Or.inr ⟨⟨by omega, hp.1.2⟩, hp.2⟩
  have hL' : Real.log (4 / 3 * y) ≤ 21 / 20 * Real.log y := by
    rw [Real.log_mul (by norm_num) hy0.ne']
    linarith
  have h1 : 19 / 40 * (4 / 3 * y) < A * Real.log (4 / 3 * y) :=
    (lt_div_iff₀ (by positivity)).1 hy'.1
  have h2 : (Bc : ℝ) * Real.log y < 21 / 40 * y := (div_lt_iff₀ hy0).1 hy.2
  have h3 : (A : ℝ) * Real.log (4 / 3 * y) ≤ 21 / 20 * (A * Real.log y) := by
    nlinarith [(Nat.cast_nonneg A : (0 : ℝ) ≤ A)]
  have hAB' : (A : ℝ) ≤ Bc + G := by exact_mod_cast hAB
  have h4 : (A : ℝ) * Real.log y ≤ (Bc + G) * Real.log y :=
    mul_le_mul_of_nonneg_right hAB' hL.le
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- Prime supply: for large `y` there are at least `y / (14 log y)` maximal ideals of `𝓔` with
norm in `(y, 4y/3]`, each of norm coprime to `72`. -/
lemma exists_primes_Ioc : ∃ T₀ : ℝ, ∀ y : ℝ, T₀ ≤ y → ∃ Ps : Finset (Ideal 𝓔),
    (∀ P ∈ Ps, P.IsMaximal ∧ P ≠ ⊥ ∧ Nat.Coprime (absNorm P) 72 ∧ y < absNorm P ∧
      (absNorm P : ℝ) ≤ 4 / 3 * y) ∧ y / (14 * Real.log y) ≤ Ps.card := by
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 eventually_card_split_primes_Ioc
  refine ⟨max T₁ 5, fun y hy => ?_⟩
  have hy5 : 5 ≤ y := (le_max_right _ _).trans hy
  set S := (Finset.Ioc ⌊y⌋₊ ⌊4 / 3 * y⌋₊).filter fun p => p.Prime ∧ p ≡ 1 [MOD 3]
  have hmem : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ p ≡ 1 [MOD 3] ∧ y < p ∧ (p : ℝ) ≤ 4 / 3 * y := by
    intro p hp
    simp only [S, Finset.mem_filter, Finset.mem_Ioc] at hp
    have hyp : y < p := (Nat.floor_lt (by linarith)).mp hp.1.1
    refine ⟨hp.2.1, ?_, hp.2.2, hyp, (Nat.cast_le.2 hp.1.2).trans (Nat.floor_le (by linarith))⟩
    have : (5 : ℝ) ≤ p := by linarith
    exact_mod_cast this
  choose! q hq using fun p hp =>
    exists_prime_above (hmem p hp).1 (hmem p hp).2.1 (hmem p hp).2.2.1
  have hinj : Set.InjOn q S := fun p hp p' hp' hpp' => by
    have h1 := (hq p hp).2.2.1
    have h2 := (hq p' hp').2.2.1
    rw [hpp'] at h1
    exact eq_of_natCast_mem (hq p' hp').1.ne_top (hmem p hp).1 (hmem p' hp').1 h1 h2
  refine ⟨S.image q, fun P hP => ?_, ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.1 hP
    obtain ⟨hmax, h0, -, -, hN⟩ := hq p hp
    obtain ⟨hpr, hp5, -, hyp, hp43⟩ := hmem p hp
    refine ⟨hmax, h0, ?_, by rw [hN]; exact hyp, by rw [hN]; exact hp43⟩
    have h2 : Nat.Coprime p 2 := (Nat.coprime_primes hpr Nat.prime_two).2 (by omega)
    have h3 : Nat.Coprime p 3 := (Nat.coprime_primes hpr Nat.prime_three).2 (by omega)
    rw [hN, show (72 : ℕ) = 2 ^ 3 * 3 ^ 2 by norm_num]
    exact (h2.pow_right 3).mul_right (h3.pow_right 2)
  · rw [Finset.card_image_of_injOn hinj]
    exact hT₁ y ((le_max_left _ _).trans hy)

/-- A maximal ideal of norm coprime to `72` is a good prime: prime, coprime to `72`, away
from six, and coprime to the ramified prime above three. -/
private lemma good_of_coprime_norm {P : Ideal 𝓔} (hP : P.IsMaximal) (h0 : P ≠ ⊥)
    (h : Nat.Coprime (absNorm P) 72) :
    Prime P ∧ IsCoprime P (span {72}) ∧ AwayFromSix P ∧ IsCoprime P lambdaIdeal := by
  have hcop (n : ℕ) (hn : n ∣ 72) : IsCoprime P (span {(n : 𝓔)}) :=
    isCoprime_of_natCast_mem (absNorm_mem P) (mem_span_singleton_self _)
      (Nat.Coprime.coprime_dvd_right hn h)
  have h72 : IsCoprime P (span {72}) := by simpa using hcop 72 dvd_rfl
  have h6 : IsCoprime P (span {6}) := by simpa using hcop 6 (by norm_num)
  have h3 : IsCoprime P (span {3}) := by simpa using hcop 3 (by norm_num)
  exact ⟨prime_of_isPrime h0 hP.isPrime, h72, ⟨h0, h6⟩,
    h3.of_isCoprime_of_dvd_right lambdaIdeal_dvd_three⟩

private lemma isCoprime_of_not_dvd {P b : Ideal 𝓔} (hP : P.IsMaximal) (h : ¬ P ∣ b) :
    IsCoprime P b := by
  rw [isCoprime_iff_sup_eq]
  by_contra hne
  refine h (dvd_iff_le.2 ?_)
  calc b ≤ P ⊔ b := le_sup_right
    _ = P := (hP.eq_of_le hne le_sup_left).symm

/-- At a good prime `P`, the entry `χ_b(P)` of a good column vanishes if `P ∣ b` and has square
one otherwise. -/
private lemma familyEntry_prime {P b : Ideal 𝓔} (hP : P.IsMaximal) (hPa : AwayFromSix P)
    (hPl : IsCoprime P lambdaIdeal) (hb : AwayFromSix b) :
    (P ∣ b → familyEntry P b = 0) ∧ (¬ P ∣ b → familyEntry P b ^ 2 = 1) := by
  constructor
  · intro h
    rw [familyEntry, eisensteinQuadraticCharacter_eq_zero_iff hb hPa]
    intro hc
    refine hP.ne_top ?_
    rw [← isCoprime_iff_sup_eq.1 hc, sup_eq_left.2 (dvd_iff_le.1 h)]
  · intro h
    rw [familyEntry, eisensteinQuadraticCharacter_of_good hb]
    exact quadraticIdealCharacter_sq hb hPa.1 (((isCoprime_of_not_dvd hP h).mul_right
      hPl).of_isCoprime_of_dvd_right (quadraticConductor_dvd b))

/-! ### Row enlargement -/

/-- Membership in the starred shell `X < N(a) ≤ 2X`. -/
lemma mem_sieveShell {X : ℝ} (hX : 0 ≤ X) {a : Ideal 𝓔} :
    a ∈ sieveShell X ↔
      X < absNorm a ∧ (absNorm a : ℝ) ≤ 2 * X ∧ Squarefree a ∧ IsCoprime a (span {72}) := by
  simp only [sieveShell, Finset.mem_filter, mem_sieveIdeals (by linarith : (0 : ℝ) ≤ 2 * X)]
  tauto

/-- Heath-Brown (1995) and Goldmakher–Louvel, §4: row enlargement for the Eisenstein
family, with `c = 8`. -/
theorem rowEnlargement : RowEnlargement := by
  apply General.rowEnlargement_of_primeCount (χ := eisensteinQuadraticCharacter) (s := span {72})
  · obtain ⟨T₀, hT₀⟩ := exists_primes_Ioc
    refine ⟨T₀, fun y hy => ?_⟩
    obtain ⟨Ps, hp, hc⟩ := hT₀ y hy
    refine ⟨Ps, fun P hP => ?_, hc⟩
    obtain ⟨hm, h0, h72, hlow, hhi⟩ := hp P hP
    exact ⟨hm, h0, (good_of_coprime_norm hm h0 h72).2.1, hlow, hhi⟩
  · exact norm_familyEntry_le
  · intro P b hp hcop hb hgood
    have away (a : Ideal 𝓔) (ha : a ≠ 0) (hs : IsCoprime a (span {72})) : AwayFromSix a :=
      ⟨ha, hs.of_isCoprime_of_dvd_right (span_singleton_dvd_span_singleton_iff_dvd.mpr ⟨12, by norm_num⟩)⟩
    have hPa := away P hp.ne_zero hcop
    have hpmax : P.IsMaximal := (Ideal.isPrime_of_prime hp).isMaximal hp.ne_zero
    have h3 : IsCoprime P (span {(3 : 𝓔)}) := hcop.of_isCoprime_of_dvd_right
      (span_singleton_dvd_span_singleton_iff_dvd.mpr ⟨24, by norm_num⟩)
    exact familyEntry_prime hpmax hPa (h3.of_isCoprime_of_dvd_right lambdaIdeal_dvd_three)
      (away b hb.ne_zero hgood)

end Masullo.QRH.MeanSquare
