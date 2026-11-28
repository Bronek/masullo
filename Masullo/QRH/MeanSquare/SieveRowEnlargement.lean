import Masullo.QRH.MeanSquare.SieveIteration

/-!
# Row enlargement for the Eisenstein family

This file proves `RowEnlargement`, after Heath-Brown, *A mean value estimate for real character
sums*, Acta Arith. 72 (1995), as written out in
`gl-note/repair/lemma72-corrected.md`, §2. Let `B₁` be the least bound for the rows of norm in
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

/-! ### Prime factors of large norm -/

open Classical in
/-- The distinct prime factors of norm at least `y` of a nonzero ideal `n` from a finite set
have product of norms at most `N(n)`. -/
private lemma pow_card_filter_dvd_le {Ps : Finset (Ideal 𝓔)} (hprime : ∀ P ∈ Ps, Prime P)
    {y : ℝ} (hy : 0 ≤ y) (hnorm : ∀ P ∈ Ps, y ≤ absNorm P) {n : Ideal 𝓔} (hn : n ≠ ⊥) :
    y ^ (Ps.filter (· ∣ n)).card ≤ absNorm n := by
  classical
  set S := Ps.filter (· ∣ n)
  have hdvd : ∏ P ∈ S, P ∣ n := Finset.prod_primes_dvd n
    (fun P hP => hprime P (Finset.mem_filter.1 hP).1) (fun P hP => (Finset.mem_filter.1 hP).2)
  have hle : absNorm (∏ P ∈ S, P) ≤ absNorm n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.2 hn)) (map_dvd absNorm hdvd)
  rw [map_prod] at hle
  calc y ^ S.card = ∏ P ∈ S, y := (Finset.prod_const y).symm
    _ ≤ ∏ P ∈ S, (absNorm P : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => hy) fun P hP => hnorm P (Finset.mem_filter.1 hP).1
    _ ≤ absNorm n := by exact_mod_cast hle

/-! ### The least bound -/

/-- A finite matrix with entries of norm at most one has a least nonnegative bound. -/
private lemma exists_least_bound {ι κ : Type*} {rows : Finset ι} {cols : Finset κ}
    {H : ι → κ → ℂ} (hH : ∀ a b, ‖H a b‖ ≤ 1) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ SieveBound rows cols H B₁ ∧
      ∀ β : ℝ, 0 ≤ β → SieveBound rows cols H β → B₁ ≤ β := by
  set S := {β : ℝ | 0 ≤ β ∧ SieveBound rows cols H β}
  have hne : S.Nonempty := ⟨_, by positivity, SieveBound.of_norm_le_one hH⟩
  have hbdd : BddBelow S := ⟨0, fun β hβ => hβ.1⟩
  refine ⟨sInf S, le_csInf hne fun β hβ => hβ.1, fun z => ?_,
    fun β hβ hb => csInf_le hbdd ⟨hβ, hb⟩⟩
  have hG : 0 ≤ ∑ b ∈ cols, ‖z b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hG.eq_or_lt with h0 | hpos
  · obtain ⟨β, hβ⟩ := hne
    calc _ ≤ β * ∑ b ∈ cols, ‖z b‖ ^ 2 := hβ.2 z
      _ = _ := by rw [← h0]; ring
  · exact (div_le_iff₀ hpos).1 (le_csInf hne fun β hβ => (div_le_iff₀ hpos).2 (hβ.2 z))

/-! ### One prime -/

private lemma norm_add_sq_le' (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]

open Classical in
/-- Heath-Brown, §3, Lemma 9, for one prime `P`: the rows prime to `P` move to the rows `P a`,
the columns divisible by `P` cost `B₁`, and the rows divisible by `P` keep their energy. -/
private lemma rowEnergy_le_of_prime {H R R' cols : Finset (Ideal 𝓔)} {B B₁ : ℝ} (hB0 : 0 ≤ B)
    (hB : SieveBound R' cols familyEntry B) (hB₁ : SieveBound R cols familyEntry B₁)
    (hHR : H ⊆ R) {P : Ideal 𝓔} (hP0 : P ≠ 0) (hmap : ∀ a ∈ H, ¬ P ∣ a → P * a ∈ R')
    (hzero : ∀ b ∈ cols, P ∣ b → familyEntry P b = 0)
    (hsq : ∀ b ∈ cols, ¬ P ∣ b → familyEntry P b ^ 2 = 1) (z : Ideal 𝓔 → ℂ) :
    ∑ a ∈ H, ‖∑ b ∈ cols, z b * familyEntry a b‖ ^ 2 ≤
      2 * B * ∑ b ∈ cols, ‖z b‖ ^ 2 + 2 * B₁ * ∑ b ∈ cols with P ∣ b, ‖z b‖ ^ 2 +
        ∑ a ∈ H with P ∣ a, ‖∑ b ∈ cols, z b * familyEntry a b‖ ^ 2 := by
  classical
  set w : Ideal 𝓔 → ℂ := fun b => z b * familyEntry P b
  set v : Ideal 𝓔 → ℂ := fun b => if P ∣ b then z b else 0
  have hsplit (a : Ideal 𝓔) : ∑ b ∈ cols, z b * familyEntry a b =
      ∑ b ∈ cols, w b * familyEntry (P * a) b + ∑ b ∈ cols, v b * familyEntry a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have h0 := hzero b hb
    have h1 := hsq b hb
    simp only [w, v, familyEntry, map_mul] at h0 h1 ⊢
    by_cases h : P ∣ b
    · simp [h, h0 h]
    · simp only [h, ite_false, zero_mul, add_zero]
      linear_combination (-(z b * eisensteinQuadraticCharacter b a)) * h1 h
  have hw : ∑ b ∈ cols, ‖w b‖ ^ 2 ≤ ∑ b ∈ cols, ‖z b‖ ^ 2 := by
    refine Finset.sum_le_sum fun b _ => ?_
    simp only [w, norm_mul]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_familyEntry_le _ _)
  have hv : ∑ b ∈ cols, ‖v b‖ ^ 2 = ∑ b ∈ cols with P ∣ b, ‖z b‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [v]
    split_ifs <;> simp
  set Hc := H.filter (¬ P ∣ ·)
  have himage : Hc.image (P * ·) ⊆ R' := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact hmap a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2
  have hgood : ∑ a ∈ Hc, ‖∑ b ∈ cols, z b * familyEntry a b‖ ^ 2 ≤
      2 * B * ∑ b ∈ cols, ‖z b‖ ^ 2 + 2 * B₁ * ∑ b ∈ cols with P ∣ b, ‖z b‖ ^ 2 := by
    calc _ ≤ ∑ a ∈ Hc, (2 * ‖∑ b ∈ cols, w b * familyEntry (P * a) b‖ ^ 2 +
          2 * ‖∑ b ∈ cols, v b * familyEntry a b‖ ^ 2) :=
          Finset.sum_le_sum fun a _ => by rw [hsplit a]; exact norm_add_sq_le' _ _
      _ = 2 * ∑ x ∈ Hc.image (P * ·), ‖∑ b ∈ cols, w b * familyEntry x b‖ ^ 2 +
          2 * ∑ a ∈ Hc, ‖∑ b ∈ cols, v b * familyEntry a b‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_image fun x _ y _ hxy => mul_left_cancel₀ hP0 hxy]
      _ ≤ 2 * (B * ∑ b ∈ cols, ‖w b‖ ^ 2) + 2 * (B₁ * ∑ b ∈ cols, ‖v b‖ ^ 2) := by
          gcongr
          · exact (Finset.sum_le_sum_of_subset_of_nonneg himage
              fun _ _ _ => sq_nonneg _).trans (hB w)
          · exact (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans hHR)
              fun _ _ _ => sq_nonneg _).trans (hB₁ v)
      _ ≤ _ := by
          rw [hv]
          nlinarith [mul_le_mul_of_nonneg_left hw hB0]
  rw [← Finset.sum_filter_add_sum_filter_not H (P ∣ ·)]
  linarith

/-! ### Averaging over the primes -/

/-- Double counting: if every `b ∈ s` is related to at most `k` elements of `Ps`, the sum over
`P ∈ Ps` of the sums over the `b` related to `P` is at most `k` times the sum over `s`. -/
private lemma sum_sum_filter_le {α β : Type*} (Ps : Finset α) (s : Finset β)
    (r : α → β → Prop) [∀ P b, Decidable (r P b)] {k : ℝ}
    (hk : ∀ b ∈ s, ((Ps.filter (r · b)).card : ℝ) ≤ k) {f : β → ℝ} (hf : ∀ b ∈ s, 0 ≤ f b) :
    ∑ P ∈ Ps, ∑ b ∈ s with r P b, f b ≤ k * ∑ b ∈ s, f b := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hk b hb) (hf b hb)

open Classical in
/-- Averaging the bound of `rowEnergy_le_of_prime` over a set `Ps` of primes, each row and column
being divisible by at most `k ≤ #Ps / 12` of them, gives `2B + B₁/4` for the rows `H`. -/
private lemma sieveBound_half {H R R' cols : Finset (Ideal 𝓔)} {B B₁ k : ℝ} (hB0 : 0 ≤ B)
    (hB₁0 : 0 ≤ B₁) (hB : SieveBound R' cols familyEntry B)
    (hB₁ : SieveBound R cols familyEntry B₁) (hHR : H ⊆ R) (Ps : Finset (Ideal 𝓔))
    (hpos : 0 < Ps.card) (hk0 : 0 ≤ k) (hk : 12 * k ≤ Ps.card)
    (hP : ∀ P ∈ Ps, P ≠ 0 ∧ (∀ a ∈ H, ¬ P ∣ a → P * a ∈ R') ∧
      (∀ b ∈ cols, P ∣ b → familyEntry P b = 0) ∧
      (∀ b ∈ cols, ¬ P ∣ b → familyEntry P b ^ 2 = 1))
    (hrow : ∀ a ∈ H, ((Ps.filter (· ∣ a)).card : ℝ) ≤ k)
    (hcol : ∀ b ∈ cols, ((Ps.filter (· ∣ b)).card : ℝ) ≤ k) :
    SieveBound H cols familyEntry (2 * B + B₁ / 4) := by
  classical
  intro z
  set S := ∑ a ∈ H, ‖∑ b ∈ cols, z b * familyEntry a b‖ ^ 2
  set Z := ∑ b ∈ cols, ‖z b‖ ^ 2
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : (Ps.card : ℝ) * S ≤ Ps.card * (2 * B * Z) +
      2 * B₁ * ∑ P ∈ Ps, ∑ b ∈ cols with P ∣ b, ‖z b‖ ^ 2 +
      ∑ P ∈ Ps, ∑ a ∈ H with P ∣ a, ‖∑ b ∈ cols, z b * familyEntry a b‖ ^ 2 := by
    calc (Ps.card : ℝ) * S = ∑ P ∈ Ps, S := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ Ps, (2 * B * Z + 2 * B₁ * ∑ b ∈ cols with P ∣ b, ‖z b‖ ^ 2 +
          ∑ a ∈ H with P ∣ a, ‖∑ b ∈ cols, z b * familyEntry a b‖ ^ 2) := by
          refine Finset.sum_le_sum fun P hP' => ?_
          obtain ⟨h0, hmap, hzero, hsq⟩ := hP P hP'
          exact rowEnergy_le_of_prime hB0 hB hB₁ hHR h0 hmap hzero hsq z
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum]
  have hc := sum_sum_filter_le Ps cols (fun P b => P ∣ b) hcol
    (f := fun b => ‖z b‖ ^ 2) fun _ _ => sq_nonneg _
  have hr := sum_sum_filter_le Ps H (fun P a => P ∣ a) hrow
    (f := fun a => ‖∑ b ∈ cols, z b * familyEntry a b‖ ^ 2) fun _ _ => sq_nonneg _
  have hSR : S ≤ B₁ * Z := hB₁.restrict hHR subset_rfl z
  have h1 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * B₁)
  have h2 := mul_le_mul_of_nonneg_left hSR hk0
  have h3 := mul_le_mul_of_nonneg_right hk (mul_nonneg hB₁0 hZ)
  have hcard : (0 : ℝ) < Ps.card := by exact_mod_cast hpos
  refine le_of_mul_le_mul_left ?_ hcard
  nlinarith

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
  classical
  obtain ⟨T₀, hT₀⟩ := exists_primes_Ioc
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨504 + (3 * |T₀| + 3) / Real.log 2, 8,
    add_nonneg (by norm_num) (div_nonneg (by positivity) hl2.le), by norm_num,
    fun X N T B hX hN hT hCT hB0 hB => ?_⟩
  have hXN : 2 ≤ 2 * X * N := by nlinarith
  have hlogXN : Real.log 2 ≤ Real.log (2 * X * N) := Real.log_le_log (by norm_num) hXN
  have hT504 : 504 * Real.log (2 * X * N) ≤ T := by
    have : 0 ≤ (3 * |T₀| + 3) / Real.log 2 * Real.log (2 * X * N) :=
      mul_nonneg (div_nonneg (by positivity) hl2.le) (hl2.le.trans hlogXN)
    nlinarith
  have hTbig : 3 * |T₀| + 3 ≤ T := by
    have h := mul_le_mul_of_nonneg_left hlogXN
      (by positivity : (0 : ℝ) ≤ (3 * |T₀| + 3) / Real.log 2)
    rw [div_mul_cancel₀ _ hl2.ne'] at h
    nlinarith
  have hT₀abs := le_abs_self T₀
  have hT3 : 3 ≤ T := by linarith [abs_nonneg T₀]
  obtain ⟨Ps₁, hPs₁, hc₁⟩ := hT₀ T (by linarith)
  obtain ⟨Ps₂, hPs₂, hc₂⟩ := hT₀ (2 / 3 * T) (by linarith)
  obtain ⟨B₁, hB₁0, hB₁, hmin⟩ :=
    exists_least_bound (rows := sieveShell X) (cols := sieveShell N) norm_familyEntry_le
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  set k : ℝ := 2 * Real.log (2 * X * N) / Real.log T
  have hk0 : 0 ≤ k := div_nonneg (by linarith) hlogT.le
  have h21 : 12 * k ≤ T / (21 * Real.log T) := by
    rw [le_div_iff₀ (by positivity)]
    simp only [k]
    rw [show 12 * (2 * Real.log (2 * X * N) / Real.log T) * (21 * Real.log T) =
      504 * Real.log (2 * X * N) by field_simp; ring]
    exact hT504
  have hpos21 : 0 < T / (21 * Real.log T) := by positivity
  have hlog23 : Real.log T ≤ 2 * Real.log (2 / 3 * T) := by
    have h : Real.log T ≤ Real.log ((2 / 3 * T) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hc₁' : T / (21 * Real.log T) ≤ Ps₁.card :=
    le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) hc₁
  have hc₂' : T / (21 * Real.log T) ≤ Ps₂.card := by
    refine le_trans ?_ hc₂
    have hl : Real.log (2 / 3 * T) ≤ Real.log T :=
      Real.log_le_log (by positivity) (by linarith)
    have hl0 : 0 < Real.log (2 / 3 * T) := Real.log_pos (by linarith)
    rw [show 2 / 3 * T / (14 * Real.log (2 / 3 * T)) = T / (21 * Real.log (2 / 3 * T)) by
      field_simp; ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  -- Counting prime factors of norm above `2T/3`.
  have hcount : ∀ Ps : Finset (Ideal 𝓔), (∀ P ∈ Ps, Prime P ∧ 2 / 3 * T ≤ absNorm P) →
      ∀ n : Ideal 𝓔, n ≠ ⊥ → (absNorm n : ℝ) ≤ 2 * X * N →
        ((Ps.filter (· ∣ n)).card : ℝ) ≤ k := by
    intro Ps hPs n hn hnN
    have hpow := (pow_card_filter_dvd_le (fun P hP => (hPs P hP).1) (by positivity)
      (fun P hP => (hPs P hP).2) hn).trans hnN
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    rw [le_div_iff₀ hlogT]
    nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (Ps.filter (· ∣ n)).card)]
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hshell {Y : ℝ} (hY : 0 ≤ Y) {n : Ideal 𝓔} (hn : n ∈ sieveShell Y) :
      AwayFromSix n ∧ n ≠ ⊥ ∧ Y < absNorm n ∧ (absNorm n : ℝ) ≤ 2 * Y := by
    obtain ⟨h1, h2, h3, h4⟩ := (mem_sieveShell hY).1 hn
    refine ⟨⟨h3.ne_zero, h4.of_isCoprime_of_dvd_right ?_⟩, h3.ne_zero, h1, h2⟩
    exact span_singleton_dvd_span_singleton_iff_dvd.mpr ⟨12, by norm_num⟩
  -- One half of the rows with one set of primes.
  have hhalf : ∀ (Hs Ps : Finset (Ideal 𝓔)), Hs ⊆ sieveShell X →
      T / (21 * Real.log T) ≤ Ps.card →
      (∀ P ∈ Ps, P.IsMaximal ∧ P ≠ ⊥ ∧ Nat.Coprime (absNorm P) 72 ∧ 2 / 3 * T ≤ absNorm P) →
      (∀ P ∈ Ps, ∀ a ∈ Hs, T * X < absNorm P * absNorm a ∧
        (absNorm P : ℝ) * absNorm a ≤ 2 * (T * X)) →
      SieveBound Hs (sieveShell N) familyEntry (2 * B + B₁ / 4) := by
    intro Hs Ps hHs hcard hgood hnorm
    have hpos : 0 < Ps.card := by exact_mod_cast hpos21.trans_le hcard
    refine sieveBound_half hB0 hB₁0 hB hB₁ hHs Ps hpos hk0 (h21.trans hcard) (fun P hP => ?_)
      (fun a ha => ?_) (fun b hb => ?_)
    · obtain ⟨hmax, h0, hcop, -⟩ := hgood P hP
      obtain ⟨hpr, h72, hPa, hPl⟩ := good_of_coprime_norm hmax h0 hcop
      refine ⟨hpr.ne_zero, fun a ha hPa' => ?_, fun b hb => ?_, fun b hb => ?_⟩
      · obtain ⟨-, -, hsq, hc⟩ := (mem_sieveShell hX0).1 (hHs ha)
        obtain ⟨hlo, hhi⟩ := hnorm P hP a ha
        rw [mem_sieveShell (by positivity), map_mul]
        push_cast
        refine ⟨hlo, hhi, squarefree_mul_iff.2 ⟨(hpr.irreducible.isRelPrime_iff_not_dvd).2 hPa',
          hpr.squarefree, hsq⟩, h72.mul_left hc⟩
      · exact (familyEntry_prime hmax hPa hPl (hshell hN0 hb).1).1
      · exact (familyEntry_prime hmax hPa hPl (hshell hN0 hb).1).2
    · obtain ⟨-, hn, -, hle⟩ := hshell hX0 (hHs ha)
      refine hcount Ps (fun P hP => ?_) a hn (by nlinarith)
      obtain ⟨hmax, h0, hcop, hT'⟩ := hgood P hP
      exact ⟨(good_of_coprime_norm hmax h0 hcop).1, hT'⟩
    · obtain ⟨-, hn, -, hle⟩ := hshell hN0 hb
      refine hcount Ps (fun P hP => ?_) b hn (by nlinarith)
      obtain ⟨hmax, h0, hcop, hT'⟩ := hgood P hP
      exact ⟨(good_of_coprime_norm hmax h0 hcop).1, hT'⟩
  have hsum : SieveBound (sieveShell X) (sieveShell N) familyEntry (4 * B + B₁ / 2) := by
    intro z
    rw [← Finset.sum_filter_add_sum_filter_not (sieveShell X)
      (fun a => (absNorm a : ℝ) ≤ 3 / 2 * X)]
    have h1 := hhalf ((sieveShell X).filter fun a => (absNorm a : ℝ) ≤ 3 / 2 * X) Ps₁
      (Finset.filter_subset _ _) hc₁' (fun P hP => by
        obtain ⟨h1, h2, h3, h4, -⟩ := hPs₁ P hP
        exact ⟨h1, h2, h3, by linarith⟩) (fun P hP a ha => by
        obtain ⟨-, -, -, h4, h5⟩ := hPs₁ P hP
        obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
        obtain ⟨-, -, hlo, -⟩ := hshell hX0 ha
        constructor <;> nlinarith) z
    have h2 := hhalf ((sieveShell X).filter fun a => ¬ (absNorm a : ℝ) ≤ 3 / 2 * X) Ps₂
      (Finset.filter_subset _ _) hc₂' (fun P hP => by
        obtain ⟨h1, h2, h3, h4, -⟩ := hPs₂ P hP
        exact ⟨h1, h2, h3, h4.le⟩) (fun P hP a ha => by
        obtain ⟨-, -, -, h4, h5⟩ := hPs₂ P hP
        obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
        obtain ⟨-, -, -, hhi⟩ := hshell hX0 ha
        push Not at ha'
        constructor <;> nlinarith) z
    have hZ : 0 ≤ ∑ b ∈ sieveShell N, ‖z b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have := hmin _ (by positivity) hsum
  exact hB₁.mono (by linarith)

end Masullo.QRH.MeanSquare
