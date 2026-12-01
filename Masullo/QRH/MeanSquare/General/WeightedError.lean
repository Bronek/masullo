import Masullo.QRH.MeanSquare.General.DivisorSeparation

/-! # Dyadic allocation of divisors in the fixed-gcd errors -/

noncomputable section

open NumberField Ideal Finset UniqueFactorizationMonoid

namespace Masullo.QRH.MeanSquare.General

variable {K : Type} [Field K] [NumberField K]
local notation "𝓞_K" => 𝓞 K
local notation "𝓘" => Ideal 𝓞_K

variable {s : Ideal (𝓞 K)} {H : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ}

open Classical in
def coprimePairs (s : 𝓘) (P : ℝ) : Finset (𝓘 × 𝓘) :=
  (shell s P ×ˢ shell s P).filter fun p => IsCoprime p.1 p.2

lemma mem_divisorBlock_two_pow_iff {d : 𝓘} (hd : 1 ≤ absNorm d) (i : ℕ) :
    d ∈ divisorBlock K ((2 : ℝ) ^ i) ↔ Nat.log 2 (absNorm d) = i := by
  rw [Nat.log_eq_iff (Or.inr ⟨one_lt_two, by omega⟩), divisorBlock, Finset.mem_filter,
    mem_idealsLe (by positivity), pow_succ]
  constructor
  · rintro ⟨-, h1, h2⟩
    constructor
    · exact_mod_cast h1
    · have : (absNorm d : ℝ) < ((2 ^ i * 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  · rintro ⟨h1, h2⟩
    have h1' : ((2 ^ i : ℕ) : ℝ) ≤ absNorm d := by exact_mod_cast h1
    have h2' : (absNorm d : ℝ) < ((2 ^ i * 2 : ℕ) : ℝ) := by exact_mod_cast h2
    push_cast at h1' h2'
    exact ⟨by linarith, h1', by linarith⟩

/-- Ideals of norm in `[1, X]` split into the dyadic blocks `divisorBlock (2^i)`,
`i < size ⌊X⌋`. -/
theorem sum_eq_sum_divisorBlock {S : Finset 𝓘} {X : ℝ}
    (hS : ∀ d ∈ S, 1 ≤ absNorm d ∧ (absNorm d : ℝ) ≤ X) {M : Type*} [AddCommMonoid M]
    (f : 𝓘 → M) :
    ∑ d ∈ S, f d = ∑ i ∈ range (Nat.size ⌊X⌋₊),
      ∑ d ∈ S.filter (· ∈ divisorBlock K ((2 : ℝ) ^ i)), f d := by
  classical
  have hmaps : ∀ d ∈ S, Nat.log 2 (absNorm d) ∈ range (Nat.size ⌊X⌋₊) := fun d hd => by
    rw [Finset.mem_range, Nat.lt_size]
    refine (Nat.pow_log_le_self 2 (by have := (hS d hd).1; omega)).trans ?_
    exact Nat.le_floor (hS d hd).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ fun _ _ => rfl
  exact Finset.filter_congr fun d hd => (mem_divisorBlock_two_pow_iff (hS d hd).1 i).symm

open Classical in
private lemma sum_divisors_filter_block {b : 𝓘} (hb : b ≠ ⊥) (i : ℕ) {M : Type*}
    [AddCommMonoid M] (f : 𝓘 → M) :
    ∑ d ∈ (idealDivisors b).filter (· ∈ divisorBlock K ((2 : ℝ) ^ i)), f d =
      ∑ d ∈ divisorBlock K ((2 : ℝ) ^ i), if d ∣ b then f d else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Finset.mem_filter, mem_idealDivisors hb]
  tauto

private lemma mem_divisors_bounds {P : ℝ} (hP : 0 ≤ P) {b : 𝓘} (hb : b ∈ shell s P) :
    ∀ d ∈ idealDivisors b, 1 ≤ absNorm d ∧ (absNorm d : ℝ) ≤ 2 * P := by
  have hb' := (mem_shell hP).mp hb
  have hb0 : b ≠ ⊥ := hb'.2.2.1.ne_zero
  intro d hd
  rw [mem_idealDivisors hb0] at hd
  have h1 : (absNorm d : ℝ) ≤ absNorm b := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hb0)) (map_dvd absNorm hd)
  refine ⟨?_, h1.trans hb'.2.1⟩
  refine Nat.one_le_iff_ne_zero.mpr fun h0 => hb0 ?_
  rw [absNorm_eq_zero_iff] at h0
  subst h0
  exact eq_bot_iff.mpr (Ideal.dvd_iff_le.mp hd)

open Classical in
private lemma sum_idealDivisors_blocks {P : ℝ} (hP : 0 ≤ P) {b c : 𝓘} (hb : b ∈ shell s P)
    (hc : c ∈ shell s P) (hbc : IsCoprime b c) {M : Type*} [AddCommMonoid M]
    (F : 𝓘 → M) :
    ∑ d ∈ idealDivisors (b * c), F d =
      ∑ i ∈ range (Nat.size ⌊2 * P⌋₊), ∑ k ∈ range (Nat.size ⌊2 * P⌋₊),
        ∑ d₁ ∈ divisorBlock K ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock K ((2 : ℝ) ^ k),
          if d₁ ∣ b ∧ d₂ ∣ c then F (d₁ * d₂) else 0 := by
  have hb0 : b ≠ ⊥ := ((mem_shell hP).mp hb).2.2.1.ne_zero
  have hc0 : c ≠ ⊥ := ((mem_shell hP).mp hc).2.2.1.ne_zero
  rw [sum_idealDivisors_mul_coprime hb0 hc0 hbc,
    sum_eq_sum_divisorBlock (mem_divisors_bounds hP hb)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ d₁ : 𝓘, ∑ d₂ ∈ idealDivisors c, F (d₁ * d₂) =
      ∑ k ∈ range (Nat.size ⌊2 * P⌋₊), ∑ d₂ ∈ divisorBlock K ((2 : ℝ) ^ k),
        if d₂ ∣ c then F (d₁ * d₂) else 0 := fun d₁ => by
    rw [sum_eq_sum_divisorBlock (mem_divisors_bounds hP hc)]
    exact Finset.sum_congr rfl fun k _ => sum_divisors_filter_block hc0 k _
  simp only [this]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [sum_divisors_filter_block hb0 i]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  by_cases h : d₁ ∣ b <;> simp [h]

open Classical in
/-- The divisor sums over the reduced pairs, split into the dyadic blocks of `d₁ ∣ b` and
`d₂ ∣ c`. -/
theorem sum_coprimePairs_blocks {P : ℝ} (hP : 0 ≤ P) {M : Type*} [AddCommMonoid M]
    (Φ : 𝓘 → 𝓘 × 𝓘 → M) :
    ∑ p ∈ coprimePairs s P, ∑ d ∈ idealDivisors (p.1 * p.2), Φ d p =
      ∑ i ∈ range (Nat.size ⌊2 * P⌋₊), ∑ k ∈ range (Nat.size ⌊2 * P⌋₊),
        ∑ d₁ ∈ divisorBlock K ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock K ((2 : ℝ) ^ k),
          ∑ p ∈ (shell s P ×ˢ shell s P).filter
            (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2), Φ (d₁ * d₂) p := by
  simp only [Finset.sum_filter, coprimePairs]
  have h1 : ∀ p ∈ shell s P ×ˢ shell s P,
      (if IsCoprime p.1 p.2 then ∑ d ∈ idealDivisors (p.1 * p.2), Φ d p else 0) =
        ∑ i ∈ range (Nat.size ⌊2 * P⌋₊), ∑ k ∈ range (Nat.size ⌊2 * P⌋₊),
          ∑ d₁ ∈ divisorBlock K ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock K ((2 : ℝ) ^ k),
            if IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2 then Φ (d₁ * d₂) p else 0 := by
    intro p hp
    rw [Finset.mem_product] at hp
    by_cases h : IsCoprime p.1 p.2
    · simp only [h, ↓reduceIte, true_and]
      rw [sum_idealDivisors_blocks hP hp.1 hp.2 h]
    · simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Finset.sum_comm]


private lemma sum_blocks_le {ι : Type*} (A : Finset ι) (n : ℕ) (f : ι → ℕ → ℕ → ℂ)
    (b : ℝ) (hb : ∀ i ∈ range n, ∀ j ∈ range n, ∑ a ∈ A, ‖f a i j‖ ≤ b) :
    ∑ a ∈ A, ‖∑ i ∈ range n, ∑ j ∈ range n, f a i j‖ ≤ (n:ℝ)^2 * b := by
  calc _ ≤ ∑ a ∈ A, ∑ i ∈ range n, ∑ j ∈ range n, ‖f a i j‖ :=
      sum_le_sum fun a _ => (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ = ∑ i ∈ range n, ∑ j ∈ range n, ∑ a ∈ A, ‖f a i j‖ := by
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ i ∈ range n, ∑ j ∈ range n, b := sum_le_sum fun i hi => sum_le_sum (hb i hi)
    _ = _ := by simp [sq, mul_assoc]

open Classical in
/-- Weighted divisor sum in [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4"), for any row and divisor weight independent of the
two columns. An admissible upper bound `Wt` for the weighted geometric means may be
taken over just the dyadic pairs where the weight is supported. -/
theorem weightedError (hH : MultiplicativeEntries s H)
    {C : ℝ} (hC : 0 ≤ C) (hcount : ∀ x : ℝ, 1 ≤ x → ((idealsLe K x).card : ℝ) ≤ C*x)
    {B P T : ℝ} (hP : 0 ≤ P) {rows : Finset 𝓘} (hrows : rows ⊆ sieveIdeals s (2*B))
    (hT : ∀ b ∈ shell s P, ((idealDivisors b).card : ℝ) ≤ T)
    (L : ℕ → ℝ) (hL : ∀ i ∈ range (Nat.size ⌊2*P⌋₊), 0 ≤ L i ∧
      SieveBound (sieveIdeals s (2*B)) (sieveIdeals s (2*P/2^i)) H (L i))
    (v v' : 𝓘 → ℂ) (τ : 𝓘 → 𝓘 → ℂ) (t : ℕ → ℕ → ℝ) {Wt : ℝ} (hWt : 0 ≤ Wt)
    (ht : ∀ a ∈ rows, ∀ i ∈ range (Nat.size ⌊2*P⌋₊), ∀ j ∈ range (Nat.size ⌊2*P⌋₊),
      ∀ d₁ ∈ divisorBlock K (2^i), ∀ d₂ ∈ divisorBlock K (2^j), ‖τ a (d₁*d₂)‖ ≤ t i j)
    (hW : ∀ i ∈ range (Nat.size ⌊2*P⌋₊), ∀ j ∈ range (Nat.size ⌊2*P⌋₊),
      t i j * √((2:ℝ)^i * 2^j) * √(L i * L j) ≤ Wt) :
    ∑ a ∈ rows, ‖∑ p ∈ coprimePairs s P, v p.1 * v' p.2 * (H a p.1 * H a p.2) *
      ∑ d ∈ idealDivisors (p.1*p.2), mu d * τ a d‖ ≤
      (Nat.size ⌊2*P⌋₊ : ℝ)^2 * ((2*C*T^2) * Wt * √(∑ b ∈ shell s P, ‖v b‖^2) *
          √(∑ b ∈ shell s P, ‖v' b‖^2)) := by
  set V := ∑ b ∈ shell s P, ‖v b‖ ^ 2
  set V' := ∑ c ∈ shell s P, ‖v' c‖ ^ 2
  set w : 𝓘 → 𝓘 × 𝓘 → ℂ := fun a p =>
    v p.1 * v' p.2 * (H a p.1 * H a p.2) with hw
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => by positivity
  have hV' : 0 ≤ V' := Finset.sum_nonneg fun _ _ => by positivity
  have hrew : ∀ a, ∑ p ∈ coprimePairs s P, v p.1 * v' p.2 *
      (H a p.1 * H a p.2) * ∑ d ∈ idealDivisors (p.1 * p.2), mu d * τ a d =
      ∑ i ∈ range (Nat.size ⌊2 * P⌋₊), ∑ k ∈ range (Nat.size ⌊2 * P⌋₊),
        ∑ d₁ ∈ divisorBlock K ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock K ((2 : ℝ) ^ k),
          ∑ p ∈ (shell s P ×ˢ shell s P).filter
            (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2),
            w a p * (mu (d₁ * d₂) * τ a (d₁ * d₂)) := by
    intro a
    simp only [Finset.mul_sum]
    exact sum_coprimePairs_blocks hP (fun d p => w a p * (mu d * τ a d))
  simp only [hrew]
  apply sum_blocks_le
  intro i hi k hk
  have hD₁ : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hD₂ : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  have hs := divisorSeparation hH hC hcount hP hD₁ hD₂ (hL i hi).1 (hL k hk).1
    (hL i hi).2 (hL k hk).2 hrows hT v v'
  set t' := max (t i k) 0
  have ht' : t' * (√((2 : ℝ) ^ i * 2 ^ k) *
      √(L i * L k)) ≤ Wt := by
    rcases le_total (t i k) 0 with h | h
    · simp only [t', max_eq_right h, zero_mul]
      exact hWt
    · simp only [t', max_eq_left h]
      rw [← mul_assoc]
      exact hW i hi k hk
  calc ∑ a ∈ rows, ‖∑ d₁ ∈ divisorBlock K ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock K ((2 : ℝ) ^ k),
        ∑ p ∈ (shell s P ×ˢ shell s P).filter
          (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2),
          w a p * (mu (d₁ * d₂) * τ a (d₁ * d₂))‖
      ≤ ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock K ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock K ((2 : ℝ) ^ k),
        t' * ‖∑ p ∈ (shell s P ×ˢ shell s P).filter
          (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2), w a p‖ := by
        refine Finset.sum_le_sum fun a ha => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun d₁ hd₁ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun d₂ hd₂ => ?_))
        rw [← Finset.sum_mul, norm_mul, mul_comm]
        refine mul_le_mul ?_ le_rfl (norm_nonneg _) (by positivity)
        rw [norm_mul]
        calc ‖mu (d₁ * d₂)‖ * ‖τ a (d₁ * d₂)‖ ≤ 1 * t i k :=
              mul_le_mul (norm_mu_le _) (ht a ha i hi k hk d₁ hd₁ d₂ hd₂) (norm_nonneg _)
                zero_le_one
          _ ≤ t' := by rw [one_mul]; exact le_max_left _ _
    _ = t' * ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock K ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock K ((2 : ℝ) ^ k),
        ‖∑ p ∈ (shell s P ×ˢ shell s P).filter
          (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2), w a p‖ := by
        simp only [Finset.mul_sum]
    _ ≤ t' * ((2*C*T^2) * √((2 : ℝ) ^ i * 2 ^ k) *
        √(L i * L k) * √V * √V') :=
        mul_le_mul_of_nonneg_left hs (le_max_right _ _)
    _ = (2*C*T^2) * (t' * (√((2 : ℝ) ^ i * 2 ^ k) *
        √(L i * L k))) * √V * √V' := by ring
    _ ≤ (2*C*T^2) * Wt * √V * √V' := by gcongr

end Masullo.QRH.MeanSquare.General
