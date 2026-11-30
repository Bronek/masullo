import Mathlib

/-! # Ideal counts and divisor bounds over a number field -/

noncomputable section

open NumberField Ideal Finset UniqueFactorizationMonoid

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓞ₖ" => 𝓞 k
local notation "𝓘" => Ideal 𝓞ₖ

open Filter

variable (k) in
/-- The ideals of norm at most `x`. -/
def idealsLe (x : ℝ) : Finset (𝓘) :=
  (Ring.HasFiniteQuotients.finite_absNorm_le ⌊x⌋₊).toFinset

lemma mem_idealsLe {x : ℝ} (hx : 0 ≤ x) {𝔞 : 𝓘} :
    𝔞 ∈ idealsLe k x ↔ (absNorm 𝔞 : ℝ) ≤ x := by
  rw [idealsLe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Nat.le_floor_iff hx]

lemma idealsLe_mono {x y : ℝ} (h : x ≤ y) : idealsLe k x ⊆ idealsLe k y := fun 𝔞 h𝔞 => by
  simp only [idealsLe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at h𝔞 ⊢
  exact h𝔞.trans (Nat.floor_mono h)

variable (k) in
lemma exists_card_idealsLe_le : ∃ K, ∀ x : ℝ, 1 ≤ x → ((idealsLe k x).card : ℝ) ≤ K * x := by
  obtain ⟨L, hL⟩ : ∃ L, Tendsto (fun s : ℝ ↦
      (Nat.card {I : 𝓘 // absNorm I ≤ s} : ℝ) / s) atTop (nhds L) :=
    ⟨_, NumberField.Ideal.tendsto_norm_le_div_atTop k⟩
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 <| hL.eventually (eventually_le_nhds (lt_add_one L))
  have hcard : ∀ s : ℝ, 0 ≤ s →
      Nat.card {I : 𝓘 // (absNorm I : ℝ) ≤ s} = (idealsLe k s).card := fun s hs => by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun I => (mem_idealsLe hs).symm)
  set s₁ := max s₀ 1
  refine ⟨max (L + 1) 0 + (idealsLe k s₁).card, fun x hx => ?_⟩
  rcases le_or_gt s₁ x with h | h
  · have h1 := hs₀ x (le_trans (le_max_left _ _) h)
    rw [hcard x (by linarith), div_le_iff₀ (by linarith)] at h1
    nlinarith [le_max_left (L + 1) 0, (Nat.cast_nonneg _ : (0 : ℝ) ≤ (idealsLe k s₁).card)]
  · have h1 : ((idealsLe k x).card : ℝ) ≤ (idealsLe k s₁).card :=
      mod_cast Finset.card_le_card (idealsLe_mono h.le)
    nlinarith [le_max_right (L + 1) 0, (Nat.cast_nonneg _ : (0 : ℝ) ≤ (idealsLe k s₁).card)]

/-- The ideal divisors of `n`. For `n = ⊥` this is the finite set of ideals of norm zero
that divide `⊥`, which is not used. -/
def idealDivisors (n : 𝓘) : Finset (𝓘) := by
  classical
  exact (idealsLe k (absNorm n)).filter (· ∣ n)

lemma mem_idealDivisors {n d : 𝓘} (hn : n ≠ ⊥) : d ∈ idealDivisors n ↔ d ∣ n := by
  classical
  unfold idealDivisors
  rw [Finset.mem_filter, mem_idealsLe (Nat.cast_nonneg _)]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hn))
    (map_dvd absNorm h)

omit [NumberField k] in
private lemma ne_bot_of_dvd {n d : 𝓘} (hn : n ≠ ⊥) (h : d ∣ n) : d ≠ ⊥ := by
  rintro rfl
  rw [← Ideal.zero_eq_bot] at h hn
  exact hn (zero_dvd_iff.mp h)

private lemma eq_of_count_eq {n d₁ d₂ : 𝓘} (hn : n ≠ ⊥) (h₁ : d₁ ∣ n) (h₂ : d₂ ∣ n)
    (h : ∀ P ∈ (normalizedFactors n).toFinset,
      (normalizedFactors d₁).count P = (normalizedFactors d₂).count P) : d₁ = d₂ := by
  classical
  have hd₁ : d₁ ≠ ⊥ := ne_bot_of_dvd hn h₁
  have hd₂ : d₂ ≠ ⊥ := ne_bot_of_dvd hn h₂
  have hle₁ := (dvd_iff_normalizedFactors_le_normalizedFactors hd₁ hn).mp h₁
  have hle₂ := (dvd_iff_normalizedFactors_le_normalizedFactors hd₂ hn).mp h₂
  have hf : normalizedFactors d₁ = normalizedFactors d₂ := by
    ext P
    by_cases hP : P ∈ (normalizedFactors n).toFinset
    · exact h P hP
    · have h0 : (normalizedFactors n).count P = 0 :=
        Multiset.count_eq_zero.mpr fun h => hP (Multiset.mem_toFinset.mpr h)
      rw [Nat.eq_zero_of_le_zero ((Multiset.count_le_of_le P hle₁).trans h0.le),
        Nat.eq_zero_of_le_zero ((Multiset.count_le_of_le P hle₂).trans h0.le)]
  rw [← prod_normalizedFactors_eq_self hd₁, ← prod_normalizedFactors_eq_self hd₂, hf]

/-- The divisor count is the product of `e_P + 1` over the prime powers `P^{e_P} ∥ n`. -/
lemma card_idealDivisors_le_prod {n : 𝓘} (hn : n ≠ ⊥) : (idealDivisors n).card ≤
    ∏ P ∈ (normalizedFactors n).toFinset, ((normalizedFactors n).count P + 1) := by
  classical
  set S := (normalizedFactors n).toFinset
  have hmap : ∀ d ∈ idealDivisors n, (fun P (_ : P ∈ S) => (normalizedFactors d).count P) ∈
      S.pi fun P => Finset.range ((normalizedFactors n).count P + 1) := by
    intro d hd
    have hdn := (mem_idealDivisors hn).mp hd
    have hd0 : d ≠ ⊥ := ne_bot_of_dvd hn hdn
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hd0 hn).mp hdn
    refine Finset.mem_pi.mpr fun P _ => Finset.mem_range.mpr ?_
    exact Nat.lt_succ_of_le (Multiset.count_le_of_le P hle)
  calc (idealDivisors n).card
      ≤ (S.pi fun P => Finset.range ((normalizedFactors n).count P + 1)).card :=
        Finset.card_le_card_of_injOn _ (fun d hd => hmap d hd) (by
          intro d₁ h₁ d₂ h₂ h
          refine eq_of_count_eq hn ((mem_idealDivisors hn).mp h₁)
            ((mem_idealDivisors hn).mp h₂) fun P hP => ?_
          exact congrFun (congrFun h P) hP)
    _ = _ := by rw [Finset.card_pi]; simp

private lemma one_add_le_mul_pow {b a : ℝ} (hb : 1 < b) (hab : b ≤ a) (e : ℕ) :
    (e + 1 : ℝ) ≤ max 1 (1 / (b - 1)) * a ^ e := by
  have hbern := one_add_mul_le_pow (show -2 ≤ a - 1 by linarith) e
  rw [add_sub_cancel] at hbern
  rcases le_total 1 (b - 1) with h | h
  · have : (e + 1 : ℝ) ≤ a ^ e := by nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
    exact this.trans (le_mul_of_one_le_left (pow_nonneg (by linarith) e) (le_max_left _ _))
  · have hb1 : 0 < b - 1 := by linarith
    calc (e + 1 : ℝ) = 1 / (b - 1) * ((b - 1) * (e + 1)) := by field_simp
      _ ≤ 1 / (b - 1) * a ^ e := by
          gcongr
          nlinarith [(Nat.cast_nonneg e : (0 : ℝ) ≤ e)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (by linarith) e)

/-- The ideal divisor bound `τ(n) ≤ C_s (Nn)^s`. -/
theorem card_idealDivisors_le {s : ℝ} (hs : 0 < s) : ∃ C ≥ (0 : ℝ), ∀ n : 𝓘, n ≠ ⊥ →
    ((idealDivisors n).card : ℝ) ≤ C * (absNorm n : ℝ) ^ s := by
  classical
  let T := idealsLe k ((2 : ℝ) ^ (1 / s))
  set b : ℝ := (2 : ℝ) ^ s
  have hb : 1 < b := Real.one_lt_rpow (by norm_num) hs
  set K : ℝ := max 1 (1 / (b - 1))
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨K ^ T.card, by positivity, fun n hn => ?_⟩
  set S := (normalizedFactors n).toFinset
  set e : 𝓘 → ℕ := fun P => (normalizedFactors n).count P
  have hprime : ∀ P ∈ S, Prime P := fun P hP =>
    prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)
  have hnorm2 : ∀ P ∈ S, (2 : ℝ) ≤ absNorm P := by
    intro P hP
    have hP := hprime P hP
    have h0 : absNorm P ≠ 0 := absNorm_eq_zero_iff.not.mpr hP.ne_zero
    have h1 : absNorm P ≠ 1 :=
      absNorm_eq_one_iff.not.mpr (by rw [← Ideal.one_eq_top]; exact hP.ne_one)
    have h2 : 2 ≤ absNorm P := by omega
    exact_mod_cast h2
  set c : 𝓘 → ℝ := fun P => if P ∈ T then K else 1
  have hfac : ∀ P ∈ S, ((e P + 1 : ℕ) : ℝ) ≤ c P * ((absNorm P : ℝ) ^ s) ^ e P := by
    intro P hP
    have hbP : b ≤ (absNorm P : ℝ) ^ s :=
      Real.rpow_le_rpow (by norm_num) (hnorm2 P hP) hs.le
    push_cast
    by_cases hT : P ∈ T
    · simp only [c, hT, ↓reduceIte]
      exact one_add_le_mul_pow hb hbP _
    · simp only [c, hT, ↓reduceIte, one_mul]
      have h2 : (2 : ℝ) ≤ (absNorm P : ℝ) ^ s := by
        have h : (2 : ℝ) ^ (1 / s) < absNorm P := by
          by_contra h
          exact hT ((mem_idealsLe (by positivity)).mpr (not_lt.mp h))
        calc (2 : ℝ) = ((2 : ℝ) ^ (1 / s)) ^ s := by
              rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hs.ne', Real.rpow_one]
          _ ≤ _ := Real.rpow_le_rpow (by positivity) h.le hs.le
      calc (e P + 1 : ℝ) ≤ 2 ^ e P := by
            exact_mod_cast Nat.lt_two_pow_self
        _ ≤ _ := pow_le_pow_left₀ (by norm_num) h2 _
  have hc : ∏ P ∈ S, c P ≤ K ^ T.card := by
    calc ∏ P ∈ S, c P = ∏ P ∈ S.filter (· ∈ T), K := by
          rw [Finset.prod_filter]
      _ = K ^ (S.filter (· ∈ T)).card := Finset.prod_const _
      _ ≤ K ^ T.card := pow_le_pow_right₀ hK (Finset.card_le_card fun P hP =>
          (Finset.mem_filter.mp hP).2)
  have hN : (absNorm n : ℝ) = ∏ P ∈ S, (absNorm P : ℝ) ^ e P := by
    conv_lhs => rw [← prod_normalizedFactors_eq_self hn]
    rw [map_multiset_prod, Nat.cast_multiset_prod, Multiset.map_map,
      Finset.prod_multiset_map_count]
    rfl
  calc ((idealDivisors n).card : ℝ)
      ≤ ∏ P ∈ S, ((e P + 1 : ℕ) : ℝ) := by exact_mod_cast card_idealDivisors_le_prod hn
    _ ≤ ∏ P ∈ S, (c P * ((absNorm P : ℝ) ^ s) ^ e P) :=
        Finset.prod_le_prod₀ (fun _ _ => by positivity) hfac
    _ = (∏ P ∈ S, c P) * ∏ P ∈ S, ((absNorm P : ℝ) ^ e P) ^ s := by
        rw [Finset.prod_mul_distrib]
        congr 1
        refine Finset.prod_congr rfl fun P _ => ?_
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
          ← Real.rpow_mul (by positivity), mul_comm]
    _ ≤ K ^ T.card * (absNorm n : ℝ) ^ s := by
        rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity), ← hN]
        gcongr


end Masullo.QRH.MeanSquare.General
