import Masullo.QRH.MeanSquare.SieveErrorTools
import Masullo.QRH.MeanSquare.SieveFourierSeparation

/-!
# The divisor-separated pair sum with a divisor weight

The proof of [§4, (12a)](../../../docs/gl-sieve/report.md#eq-12a) separates the divisor sum for each of the five errors.
At each row `a`, the pair sum runs over coprime `b, c` of the shell `(P, 2P]` carrying a
divisor sum `Σ_{d ∣ b c} μ(d) τ(a, d)`. The divisor `d = d₁ d₂` splits with `d₁ ∣ b`, `d₂ ∣ c`,
the norms fall into dyadic blocks `2^i, 2^k ≤ 2P`, and each pair of blocks is bounded by
`exists_divisor_separation`. A uniform bound `t i k` for `τ` on the blocks `(i, k)` enters only
through `t i k √(2^i 2^k) H_{i k} ≤ Wt`, with `H_{ik}` the geometric mean of the two cutoff
bounds.
-/

noncomputable section

open NumberField Ideal Finset
open scoped SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

section Reduction

open Classical in
private lemma sum_divisors_filter_block {b : Ideal 𝓔} (hb : b ≠ ⊥) (i : ℕ) {M : Type*}
    [AddCommMonoid M] (f : Ideal 𝓔 → M) :
    ∑ d ∈ (idealDivisors b).filter (· ∈ divisorBlock ((2 : ℝ) ^ i)), f d =
      ∑ d ∈ divisorBlock ((2 : ℝ) ^ i), if d ∣ b then f d else 0 := by
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  simp only [Finset.mem_filter, mem_idealDivisors hb]
  tauto

private lemma mem_divisors_bounds {P : ℝ} {b : Ideal 𝓔} (hb : b ∈ sieveShell P) :
    ∀ d ∈ idealDivisors b, 1 ≤ absNorm d ∧ (absNorm d : ℝ) ≤ 2 * P := by
  have hb' := starred_of_mem_sieveShell hb
  have hb0 : b ≠ ⊥ := hb'.2.1.1.1
  intro d hd
  rw [mem_idealDivisors hb0] at hd
  have h1 : (absNorm d : ℝ) ≤ absNorm b := by exact_mod_cast absNorm_le_of_dvd hb0 hd
  refine ⟨?_, h1.trans hb'.2.2.2⟩
  refine Nat.one_le_iff_ne_zero.mpr fun h0 => hb0 ?_
  rw [absNorm_eq_zero_iff] at h0
  subst h0
  exact eq_bot_iff.mpr (Ideal.dvd_iff_le.mp hd)

open Classical in
private lemma sum_idealDivisors_blocks {P : ℝ} {b c : Ideal 𝓔} (hb : b ∈ sieveShell P)
    (hc : c ∈ sieveShell P) (hbc : IsCoprime b c) {M : Type*} [AddCommMonoid M]
    (F : Ideal 𝓔 → M) :
    ∑ d ∈ idealDivisors (b * c), F d =
      ∑ i ∈ range (Nat.size ⌊2 * P⌋₊), ∑ k ∈ range (Nat.size ⌊2 * P⌋₊),
        ∑ d₁ ∈ divisorBlock ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock ((2 : ℝ) ^ k),
          if d₁ ∣ b ∧ d₂ ∣ c then F (d₁ * d₂) else 0 := by
  have hb0 : b ≠ ⊥ := (starred_of_mem_sieveShell hb).2.1.1.1
  have hc0 : c ≠ ⊥ := (starred_of_mem_sieveShell hc).2.1.1.1
  rw [sum_idealDivisors_mul_coprime hb0 hc0 hbc,
    sum_eq_sum_divisorBlock (mem_divisors_bounds hb)]
  refine Finset.sum_congr rfl fun i _ => ?_
  have : ∀ d₁ : Ideal 𝓔, ∑ d₂ ∈ idealDivisors c, F (d₁ * d₂) =
      ∑ k ∈ range (Nat.size ⌊2 * P⌋₊), ∑ d₂ ∈ divisorBlock ((2 : ℝ) ^ k),
        if d₂ ∣ c then F (d₁ * d₂) else 0 := fun d₁ => by
    rw [sum_eq_sum_divisorBlock (mem_divisors_bounds hc)]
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
private lemma sum_reducedPairs_blocks (P : ℝ) {M : Type*} [AddCommMonoid M]
    (Φ : Ideal 𝓔 → Ideal 𝓔 × Ideal 𝓔 → M) :
    ∑ p ∈ reducedPairs P, ∑ d ∈ idealDivisors (p.1 * p.2), Φ d p =
      ∑ i ∈ range (Nat.size ⌊2 * P⌋₊), ∑ k ∈ range (Nat.size ⌊2 * P⌋₊),
        ∑ d₁ ∈ divisorBlock ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock ((2 : ℝ) ^ k),
          ∑ p ∈ (sieveShell P ×ˢ sieveShell P).filter
            (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2), Φ (d₁ * d₂) p := by
  simp only [Finset.sum_filter, reducedPairs]
  have h1 : ∀ p ∈ sieveShell P ×ˢ sieveShell P,
      (if IsCoprime p.1 p.2 then ∑ d ∈ idealDivisors (p.1 * p.2), Φ d p else 0) =
        ∑ i ∈ range (Nat.size ⌊2 * P⌋₊), ∑ k ∈ range (Nat.size ⌊2 * P⌋₊),
          ∑ d₁ ∈ divisorBlock ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock ((2 : ℝ) ^ k),
            if IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2 then Φ (d₁ * d₂) p else 0 := by
    intro p hp
    rw [Finset.mem_product] at hp
    by_cases h : IsCoprime p.1 p.2
    · simp only [h, ↓reduceIte, true_and]
      rw [sum_idealDivisors_blocks hp.1 hp.2 h]
    · simp [h]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  rw [Finset.sum_comm]

/-- The `(i, k)` blocks cost a factor `(2P + 1)^(η/2)`. -/
private lemma exists_blocks_bound {η : ℝ} (hη : 0 < η) : ∃ C ≥ (0 : ℝ),
    ∀ P : ℝ, 1 ≤ P → ∀ (rows : Finset (Ideal 𝓔)) (G : Ideal 𝓔 → ℕ → ℕ → ℂ) (M : ℝ),
      (∀ i k : ℕ, (2 : ℝ) ^ i ≤ 2 * P → (2 : ℝ) ^ k ≤ 2 * P → ∑ a ∈ rows, ‖G a i k‖ ≤ M) →
      ∑ a ∈ rows, ‖∑ i ∈ range (Nat.size ⌊2 * P⌋₊), ∑ k ∈ range (Nat.size ⌊2 * P⌋₊), G a i k‖ ≤
        C * (2 * P + 1) ^ (η / 2) * M := by
  obtain ⟨Cn, hCn, hn⟩ := exists_size_floor_le (show 0 < η / 4 by positivity)
  refine ⟨Cn ^ 2, by positivity, fun P hP rows G M hG => ?_⟩
  set n := Nat.size ⌊2 * P⌋₊
  have h2P : (1 : ℝ) ≤ 2 * P := by linarith
  have hlt : ∀ i, i < n → (2 : ℝ) ^ i ≤ 2 * P := fun i hi => by
    have : 2 ^ i ≤ ⌊2 * P⌋₊ := Nat.lt_size.mp hi
    calc (2 : ℝ) ^ i = ((2 ^ i : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ⌊2 * P⌋₊ := by exact_mod_cast this
      _ ≤ 2 * P := Nat.floor_le (by linarith)
  have hn0 : 0 < n := Nat.size_pos.mpr (Nat.one_le_floor_iff _ |>.mpr h2P)
  have hM : 0 ≤ M := (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans
    (hG 0 0 (by simpa using h2P) (by simpa using h2P))
  have hnn : (n : ℝ) ^ 2 ≤ Cn ^ 2 * (2 * P + 1) ^ (η / 2) := by
    have h1 := hn (2 * P) h2P
    have h3 : (2 * P) ^ (η / 4) ≤ (2 * P + 1) ^ (η / 4) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
    have h4 : ((2 * P + 1) ^ (η / 4)) ^ 2 = (2 * P + 1) ^ (η / 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    calc (n : ℝ) ^ 2 ≤ (Cn * (2 * P + 1) ^ (η / 4)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (h1.trans (by gcongr)) 2
      _ = _ := by rw [mul_pow, h4]
  calc ∑ a ∈ rows, ‖∑ i ∈ range n, ∑ k ∈ range n, G a i k‖
      ≤ ∑ a ∈ rows, ∑ i ∈ range n, ∑ k ∈ range n, ‖G a i k‖ :=
        Finset.sum_le_sum fun a _ => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun i _ => norm_sum_le _ _)
    _ = ∑ i ∈ range n, ∑ k ∈ range n, ∑ a ∈ rows, ‖G a i k‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ ≤ ∑ i ∈ range n, ∑ k ∈ range n, M :=
        Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun k hk =>
          hG i k (hlt i (Finset.mem_range.mp hi)) (hlt k (Finset.mem_range.mp hk))
    _ = (n : ℝ) ^ 2 * M := by simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hnn hM

open Classical in
/-- Möbius detection of coprimality for a general pair kernel. -/
private lemma sum_coprime_dvd_dvd_eq' (S T : Finset (Ideal 𝓔)) (hS : ∀ b ∈ S, Squarefree b)
    (hT : ∀ b ∈ S, ∀ r, r ∣ b → r ∈ T) (d₁ d₂ : Ideal 𝓔) (F : Ideal 𝓔 → Ideal 𝓔 → ℂ) :
    ∑ p ∈ (S ×ˢ S).filter (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2), F p.1 p.2 =
      ∑ r ∈ T, mu r * ∑ b ∈ S.filter (fun b => d₁ ∣ b ∧ r ∣ b),
        ∑ c ∈ S.filter (fun c => d₂ ∣ c ∧ r ∣ c), F b c := by
  have h1 : ∀ p ∈ S ×ˢ S, (if IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2 then F p.1 p.2 else 0) =
      ∑ r ∈ T, if r ∣ p.1 ∧ r ∣ p.2 then
        mu r * (if d₁ ∣ p.1 ∧ d₂ ∣ p.2 then F p.1 p.2 else 0) else 0 := by
    intro p hp
    rw [Finset.mem_product] at hp
    have := sum_mu_dvd_dvd (hS p.2 hp.2) (T := T) (hT p.2 hp.2) (b := p.1)
    calc _ = (if IsCoprime p.1 p.2 then (1 : ℂ) else 0) *
          (if d₁ ∣ p.1 ∧ d₂ ∣ p.2 then F p.1 p.2 else 0) := by
          by_cases h1 : IsCoprime p.1 p.2 <;> by_cases h2 : d₁ ∣ p.1 ∧ d₂ ∣ p.2 <;>
            simp [h1, h2]
      _ = _ := by
          rw [← this, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> simp
  rw [Finset.sum_filter, Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_product, Finset.mul_sum]
  simp only [Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h1 : r ∣ b <;> by_cases h3 : d₁ ∣ b <;> simp only [h1, h3, true_and, and_true,
    false_and, and_false, ite_true, ite_false, Finset.sum_const_zero]
  all_goals first
    | simp; done
    | (refine Finset.sum_congr rfl fun c _ => ?_
       by_cases h2 : r ∣ c <;> by_cases h4 : d₂ ∣ c <;> simp [h2, h4])

private lemma norm_sq_sum_real_mul {N : Type} (cols : Finset N) {m : ℝ} (hm : 0 ≤ m)
    (c g : N → ℂ) :
    ‖∑ n ∈ cols, (m : ℂ) * c n * g n‖ ^ 2 = m ^ 2 * ‖∑ n ∈ cols, c n * g n‖ ^ 2 := by
  simp only [mul_assoc, ← Finset.mul_sum, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm,
    mul_pow]

/-- `exists_sqTransform_separated` with separate bounds for the two mean squares. -/
private lemma exists_sqTransform_separated_geom (f : 𝓢(ℝ, ℂ)) : ∃ A ≥ (0 : ℝ),
    ∀ {R N₁ N₂ : Type} (rows : Finset R) (cols₁ : Finset N₁) (cols₂ : Finset N₂)
      (c₁ : R → N₁ → ℂ) (c₂ : R → N₂ → ℂ) (x₁ : N₁ → ℝ) (x₂ : N₂ → ℝ) (C : R → ℝ) {U₁ U₂ : ℝ},
      (∀ n ∈ cols₁, 1 ≤ x₁ n ∧ x₁ n ≤ 2) → (∀ n ∈ cols₂, 1 ≤ x₂ n ∧ x₂ n ≤ 2) →
      (∀ ρ ∈ rows, 0 < C ρ) → 0 ≤ U₁ → 0 ≤ U₂ →
      (∀ τ, ∑ ρ ∈ rows, ‖∑ n ∈ cols₁, c₁ ρ n * logCharacter τ (x₁ n)‖ ^ 2 ≤ U₁) →
      (∀ τ, ∑ ρ ∈ rows, ‖∑ n ∈ cols₂, c₂ ρ n * logCharacter τ (x₂ n)‖ ^ 2 ≤ U₂) →
      ∑ ρ ∈ rows, ‖∑ n₁ ∈ cols₁, ∑ n₂ ∈ cols₂,
          c₁ ρ n₁ * c₂ ρ n₂ * sqTransform f (C ρ * (x₁ n₁ * x₂ n₂))‖ ≤ A * √(U₁ * U₂) := by
  obtain ⟨A, hA0, hA⟩ := exists_sqTransform_separated f
  refine ⟨A, hA0, fun {R N₁ N₂} rows cols₁ cols₂ c₁ c₂ x₁ x₂ C {U₁ U₂} hx₁ hx₂ hC hU₁ hU₂
    hS₁ hS₂ => ?_⟩
  have key : ∀ ε : ℝ, 0 < ε → ∑ ρ ∈ rows, ‖∑ n₁ ∈ cols₁, ∑ n₂ ∈ cols₂,
      c₁ ρ n₁ * c₂ ρ n₂ * sqTransform f (C ρ * (x₁ n₁ * x₂ n₂))‖ ≤
        A * √((U₁ + ε) * (U₂ + ε)) := by
    intro ε hε
    set U₁' := U₁ + ε with hU₁'
    set U₂' := U₂ + ε with hU₂'
    have h1 : 0 < U₁' := by positivity
    have h2 : 0 < U₂' := by positivity
    set s := √(U₂' / U₁') with hs
    have hs0 : 0 < s := Real.sqrt_pos.mpr (by positivity)
    have hs2 : s ^ 2 = U₂' / U₁' := Real.sq_sqrt (by positivity)
    set l := √s with hl
    have hl0 : 0 < l := Real.sqrt_pos.mpr hs0
    have hl2 : l ^ 2 = s := Real.sq_sqrt hs0.le
    set r := √(U₁' * U₂') with hr
    have hr1 : r = s * U₁' := by
      rw [hr, show U₁' * U₂' = (s * U₁') ^ 2 by rw [mul_pow, hs2]; field_simp,
        Real.sqrt_sq (by positivity)]
    have hr2 : U₂' = s * r := by
      rw [hr1, ← mul_assoc, ← sq, hs2]
      field_simp
    have := hA rows cols₁ cols₂ (fun ρ n => (l : ℂ) * c₁ ρ n) (fun ρ n => ((l⁻¹ : ℝ) : ℂ) * c₂ ρ n)
      x₁ x₂ C (Bd := r) hx₁ hx₂ hC ?_ ?_
    · refine le_of_eq_of_le (Finset.sum_congr rfl fun ρ _ => ?_) this
      congr 1
      refine Finset.sum_congr rfl fun n₁ _ => Finset.sum_congr rfl fun n₂ _ => ?_
      have : (l : ℂ) ≠ 0 := by exact_mod_cast hl0.ne'
      push_cast
      field_simp
    · intro τ
      simp only [norm_sq_sum_real_mul cols₁ hl0.le, hl2, ← Finset.mul_sum]
      rw [hr1]
      exact mul_le_mul_of_nonneg_left ((hS₁ τ).trans (le_add_of_nonneg_right hε.le)) hs0.le
    · intro τ
      simp only [norm_sq_sum_real_mul cols₂ (inv_nonneg.mpr hl0.le), inv_pow, hl2,
        ← Finset.mul_sum]
      calc s⁻¹ * ∑ ρ ∈ rows, ‖∑ n ∈ cols₂, c₂ ρ n * logCharacter τ (x₂ n)‖ ^ 2 ≤ s⁻¹ * U₂' :=
            mul_le_mul_of_nonneg_left ((hS₂ τ).trans (le_add_of_nonneg_right hε.le))
              (by positivity)
        _ = r := by rw [hr2]; field_simp
  have hc : Continuous fun ε : ℝ => A * √((U₁ + ε) * (U₂ + ε)) := by fun_prop
  have hlim := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  simp only [add_zero] at hlim
  exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hε => key ε hε)

open Classical in
/-- One row `(a, d₁, d₂)`: Möbius detection of coprimality, with the row index `(j, r)`. -/
private lemma norm_pair_block_le (f : 𝓢(ℝ, ℂ)) (S T : Finset (Ideal 𝓔))
    (hS : ∀ b ∈ S, Squarefree b) (hT : ∀ b ∈ S, ∀ r, r ∣ b → r ∈ T) (d₁ d₂ : Ideal 𝓔)
    (J : Finset (Ideal 𝓔)) (v v' : Ideal 𝓔 → ℂ) (e e' : Ideal 𝓔 → ℂ) (x : Ideal 𝓔 → ℝ)
    (Cj : Ideal 𝓔 → ℝ) (c : ℂ) :
    ‖∑ p ∈ (S ×ˢ S).filter (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2),
        v p.1 * v' p.2 * (e p.1 * e' p.2) * (c * ∑ j ∈ J, sqTransform f (Cj j * (x p.1 * x p.2)))‖ ≤
      ‖c‖ * ∑ j ∈ J, ∑ r ∈ T, ‖∑ b ∈ S, ∑ b' ∈ S,
        (if d₁ ∣ b ∧ r ∣ b then v b * e b else 0) *
          (if d₂ ∣ b' ∧ r ∣ b' then v' b' * e' b' else 0) *
          sqTransform f (Cj j * (x b * x b'))‖ := by
  have e1 : ∑ p ∈ (S ×ˢ S).filter (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2),
        v p.1 * v' p.2 * (e p.1 * e' p.2) * (c * ∑ j ∈ J, sqTransform f (Cj j * (x p.1 * x p.2))) =
      c * ∑ j ∈ J, ∑ p ∈ (S ×ˢ S).filter (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2),
        (v p.1 * e p.1) * (v' p.2 * e' p.2) * sqTransform f (Cj j * (x p.1 * x p.2)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun p _ => by ring
  rw [e1, norm_mul]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    (norm_nonneg _)
  rw [sum_coprime_dvd_dvd_eq' S T hS hT d₁ d₂
    (fun b b' => (v b * e b) * (v' b' * e' b') * sqTransform f (Cj j * (x b * x b')))]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_mu_le r)).trans_eq ?_
  congr 1
  simp only [Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases hb : d₁ ∣ b ∧ r ∣ b
  · simp only [hb, and_self, ite_true]
    refine Finset.sum_congr rfl fun b' _ => ?_
    by_cases hb' : d₂ ∣ b' ∧ r ∣ b' <;> simp [hb']
  · simp [hb]

private lemma card_divisorBlock_le' {K D : ℝ}
    (hK : ∀ x : ℝ, 1 ≤ x → ((idealsLe x).card : ℝ) ≤ K * x)
    (hD : 1 ≤ D) : ((divisorBlock D).card : ℝ) ≤ max K 0 * (2 * D) := by
  classical
  have h1 : (divisorBlock D).card ≤ (idealsLe (2 * D)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  calc _ ≤ ((idealsLe (2 * D)).card : ℝ) := Nat.cast_le.mpr h1
    _ ≤ K * (2 * D) := hK _ (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)

private lemma sqrt_block_prod {c D₁ D₂ L₁ L₂ V V' : ℝ} (hc : 0 ≤ c) (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂) (hV : 0 ≤ V) (_hV' : 0 ≤ V') :
    √(c * D₂ * (L₁ * V) * (c * D₁ * (L₂ * V'))) =
      c * √(D₁ * D₂) * √(L₁ * L₂) * √V * √V' := by
  have e : c * D₂ * (L₁ * V) * (c * D₁ * (L₂ * V')) =
      c ^ 2 * (D₁ * D₂) * (L₁ * L₂) * V * V' := by ring
  rw [e, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ c ^ 2 * (D₁ * D₂) * (L₁ * L₂) * V),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ c ^ 2 * (D₁ * D₂) * (L₁ * L₂)),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ c ^ 2 * (D₁ * D₂)),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ c ^ 2), Real.sqrt_sq hc]

end Reduction

open Classical in
theorem exists_error_separation {η : ℝ} (hη : 0 < η) : ∃ C ≥ (0 : ℝ),
    ∀ Lb : ℝ → ℝ → ℝ, IsCutoffBound Lb →
    ∀ B P : ℝ, 1 ≤ B → 1 ≤ P →
    ∀ rows : Finset (Ideal 𝓔), rows ⊆ sieveIdeals (span {72}) (2 * B) →
    ∀ (v v' : Ideal 𝓔 → ℂ) (τ : Ideal 𝓔 → Ideal 𝓔 → ℂ) (t : ℕ → ℕ → ℝ) {Wt : ℝ}, 0 ≤ Wt →
      (∀ a ∈ rows, ∀ i k : ℕ, ∀ d₁ ∈ divisorBlock ((2 : ℝ) ^ i),
        ∀ d₂ ∈ divisorBlock ((2 : ℝ) ^ k), ‖τ a (d₁ * d₂)‖ ≤ t i k) →
      (∀ i k : ℕ, (2 : ℝ) ^ i ≤ 2 * P → (2 : ℝ) ^ k ≤ 2 * P →
        t i k * √((2 : ℝ) ^ i * 2 ^ k) *
          √(Lb (2 * B) (2 * P / 2 ^ i) * Lb (2 * B) (2 * P / 2 ^ k)) ≤ Wt) →
      ∑ a ∈ rows, ‖∑ p ∈ reducedPairs P, v p.1 * v' p.2 *
          (familyEntry a p.1 * familyEntry a p.2) *
          ∑ d ∈ idealDivisors (p.1 * p.2), mu d * τ a d‖ ≤
        C * (2 * P + 1) ^ η * Wt * √(∑ b ∈ sieveShell P, ‖v b‖ ^ 2) *
          √(∑ c ∈ sieveShell P, ‖v' c‖ ^ 2) := by
  obtain ⟨C₁, hC₁, hbl⟩ := exists_blocks_bound hη
  obtain ⟨C₂, hC₂, hsep⟩ := exists_divisor_separation (show 0 < η / 2 by positivity)
  refine ⟨C₁ * C₂, by positivity, fun Lb hLb B P hB hP rows hrows v v' τ t Wt hWt ht hW => ?_⟩
  set V := ∑ b ∈ sieveShell P, ‖v b‖ ^ 2
  set V' := ∑ c ∈ sieveShell P, ‖v' c‖ ^ 2
  set w : Ideal 𝓔 → Ideal 𝓔 × Ideal 𝓔 → ℂ := fun a p =>
    v p.1 * v' p.2 * (familyEntry a p.1 * familyEntry a p.2) with hw
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => by positivity
  have hV' : 0 ≤ V' := Finset.sum_nonneg fun _ _ => by positivity
  have hrew : ∀ a, ∑ p ∈ reducedPairs P, v p.1 * v' p.2 *
      (familyEntry a p.1 * familyEntry a p.2) * ∑ d ∈ idealDivisors (p.1 * p.2), mu d * τ a d =
      ∑ i ∈ range (Nat.size ⌊2 * P⌋₊), ∑ k ∈ range (Nat.size ⌊2 * P⌋₊),
        ∑ d₁ ∈ divisorBlock ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock ((2 : ℝ) ^ k),
          ∑ p ∈ (sieveShell P ×ˢ sieveShell P).filter
            (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2),
            w a p * (mu (d₁ * d₂) * τ a (d₁ * d₂)) := by
    intro a
    simp only [Finset.mul_sum]
    exact sum_reducedPairs_blocks P (fun d p => w a p * (mu d * τ a d))
  simp only [hrew]
  have hE : (2 * P + 1) ^ η = (2 * P + 1) ^ (η / 2) * (2 * P + 1) ^ (η / 2) := by
    rw [← Real.rpow_add (by linarith)]
    congr 1
    ring
  refine (hbl P hP rows _ (C₂ * (2 * P + 1) ^ (η / 2) * Wt * √V * √V') ?_).trans_eq ?_
  · intro i k hi hk
    have hD₁ : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hD₂ : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    have hs := hsep Lb hLb B P (2 ^ i) (2 ^ k) hB hD₁ hi hD₂ hk rows hrows v v'
    set t' := max (t i k) 0
    have ht' : t' * (√((2 : ℝ) ^ i * 2 ^ k) *
        √(Lb (2 * B) (2 * P / 2 ^ i) * Lb (2 * B) (2 * P / 2 ^ k))) ≤ Wt := by
      rcases le_total (t i k) 0 with h | h
      · simp only [t', max_eq_right h, zero_mul]
        exact hWt
      · simp only [t', max_eq_left h]
        rw [← mul_assoc]
        exact hW i k hi hk
    calc ∑ a ∈ rows, ‖∑ d₁ ∈ divisorBlock ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock ((2 : ℝ) ^ k),
          ∑ p ∈ (sieveShell P ×ˢ sieveShell P).filter
            (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2),
            w a p * (mu (d₁ * d₂) * τ a (d₁ * d₂))‖
        ≤ ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock ((2 : ℝ) ^ k),
          t' * ‖∑ p ∈ (sieveShell P ×ˢ sieveShell P).filter
            (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2), w a p‖ := by
          refine Finset.sum_le_sum fun a ha => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun d₁ hd₁ => (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun d₂ hd₂ => ?_))
          rw [← Finset.sum_mul, norm_mul, mul_comm]
          refine mul_le_mul ?_ le_rfl (norm_nonneg _) (by positivity)
          rw [norm_mul]
          calc ‖mu (d₁ * d₂)‖ * ‖τ a (d₁ * d₂)‖ ≤ 1 * t i k :=
                mul_le_mul (norm_mu_le _) (ht a ha i k d₁ hd₁ d₂ hd₂) (norm_nonneg _)
                  zero_le_one
            _ ≤ t' := by rw [one_mul]; exact le_max_left _ _
      _ = t' * ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock ((2 : ℝ) ^ k),
          ‖∑ p ∈ (sieveShell P ×ˢ sieveShell P).filter
            (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2), w a p‖ := by
          simp only [Finset.mul_sum]
      _ ≤ t' * (C₂ * (2 * P + 1) ^ (η / 2) * √((2 : ℝ) ^ i * 2 ^ k) *
          √(Lb (2 * B) (2 * P / 2 ^ i) * Lb (2 * B) (2 * P / 2 ^ k)) * √V * √V') :=
          mul_le_mul_of_nonneg_left hs (le_max_right _ _)
      _ = C₂ * (2 * P + 1) ^ (η / 2) * (t' * (√((2 : ℝ) ^ i * 2 ^ k) *
          √(Lb (2 * B) (2 * P / 2 ^ i) * Lb (2 * B) (2 * P / 2 ^ k)))) * √V * √V' := by ring
      _ ≤ C₂ * (2 * P + 1) ^ (η / 2) * Wt * √V * √V' := by gcongr
  · rw [hE]
    ring

open Classical in
/-- The same with the transformed kernel `Σ_{j ∈ J} T f(C(a, d, j) x_b x_c)` of `E₃`, its two
columns separated by `exists_sqTransform_separated`; the cost is the extra factor `#J`. -/
theorem exists_error_separation_sqTransform (f : 𝓢(ℝ, ℂ)) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ (0 : ℝ),
    ∀ Lb : ℝ → ℝ → ℝ, IsCutoffBound Lb →
    ∀ B P : ℝ, 1 ≤ B → 1 ≤ P →
    ∀ rows : Finset (Ideal 𝓔), rows ⊆ sieveIdeals (span {72}) (2 * B) →
    ∀ (J : Finset (Ideal 𝓔)) (Cs : Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → ℝ) (x : Ideal 𝓔 → ℝ),
      (∀ a d j, 0 < Cs a d j) → (∀ b ∈ sieveShell P, 1 ≤ x b ∧ x b ≤ 2) →
    ∀ (v v' : Ideal 𝓔 → ℂ) (τ : Ideal 𝓔 → Ideal 𝓔 → ℂ) (t : ℕ → ℕ → ℝ) {Wt : ℝ}, 0 ≤ Wt →
      (∀ a ∈ rows, ∀ i k : ℕ, ∀ d₁ ∈ divisorBlock ((2 : ℝ) ^ i),
        ∀ d₂ ∈ divisorBlock ((2 : ℝ) ^ k), ‖τ a (d₁ * d₂)‖ ≤ t i k) →
      (∀ i k : ℕ, (2 : ℝ) ^ i ≤ 2 * P → (2 : ℝ) ^ k ≤ 2 * P →
        t i k * √((2 : ℝ) ^ i * 2 ^ k) *
          √(Lb (2 * B) (2 * P / 2 ^ i) * Lb (2 * B) (2 * P / 2 ^ k)) ≤ Wt) →
      ∑ a ∈ rows, ‖∑ p ∈ reducedPairs P, v p.1 * v' p.2 *
          (familyEntry a p.1 * familyEntry a p.2) *
          ∑ d ∈ idealDivisors (p.1 * p.2), mu d * τ a d *
            ∑ j ∈ J, sqTransform f (Cs a d j * (x p.1 * x p.2))‖ ≤
        C * (2 * P + 1) ^ η * J.card * Wt * √(∑ b ∈ sieveShell P, ‖v b‖ ^ 2) *
          √(∑ c ∈ sieveShell P, ‖v' c‖ ^ 2) := by
  obtain ⟨C₁, hC₁, hbl⟩ := exists_blocks_bound hη
  obtain ⟨A, hA0, hA⟩ := exists_sqTransform_separated_geom f
  obtain ⟨Cr, hCr, hrow⟩ := exists_row_meanSquare_le (show 0 < η / 2 by positivity)
  obtain ⟨K, hK⟩ := exists_card_idealsLe_le
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  refine ⟨C₁ * (A * (2 * K' * Cr)), by positivity,
    fun Lb hLb B P hB hP rows hrows J Cs x hCs hx v v' τ t Wt hWt ht hW => ?_⟩
  set S := sieveShell P with hSdef
  set T := idealsLe (2 * P) with hTdef
  have hS : ∀ b ∈ S, Squarefree b := fun b hb => (starred_of_mem_sieveShell hb).2.1.2
  have hT : ∀ b ∈ S, ∀ r, r ∣ b → r ∈ T := by
    intro b hb r hr
    have hb' := starred_of_mem_sieveShell hb
    rw [hTdef, mem_idealsLe (by positivity)]
    exact le_trans (by exact_mod_cast absNorm_le_of_dvd hb'.2.1.1.1 hr) hb'.2.2.2
  set V := ∑ b ∈ S, ‖v b‖ ^ 2 with hVdef
  set V' := ∑ c ∈ S, ‖v' c‖ ^ 2 with hV'def
  set w : Ideal 𝓔 → Ideal 𝓔 × Ideal 𝓔 → ℂ := fun a p =>
    v p.1 * v' p.2 * (familyEntry a p.1 * familyEntry a p.2) with hw
  have hV : 0 ≤ V := Finset.sum_nonneg fun _ _ => by positivity
  have hV' : 0 ≤ V' := Finset.sum_nonneg fun _ _ => by positivity
  have hJ : (0 : ℝ) ≤ J.card := Nat.cast_nonneg _
  have hrew : ∀ a, ∑ p ∈ reducedPairs P, v p.1 * v' p.2 *
      (familyEntry a p.1 * familyEntry a p.2) *
      ∑ d ∈ idealDivisors (p.1 * p.2), mu d * τ a d *
        ∑ j ∈ J, sqTransform f (Cs a d j * (x p.1 * x p.2)) =
      ∑ i ∈ range (Nat.size ⌊2 * P⌋₊), ∑ k ∈ range (Nat.size ⌊2 * P⌋₊),
        ∑ d₁ ∈ divisorBlock ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock ((2 : ℝ) ^ k),
          ∑ p ∈ (S ×ˢ S).filter (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2),
            w a p * (mu (d₁ * d₂) * τ a (d₁ * d₂) *
              ∑ j ∈ J, sqTransform f (Cs a (d₁ * d₂) j * (x p.1 * x p.2))) := by
    intro a
    calc _ = ∑ p ∈ reducedPairs P, ∑ d ∈ idealDivisors (p.1 * p.2), w a p *
          (mu d * τ a d * ∑ j ∈ J, sqTransform f (Cs a d j * (x p.1 * x p.2))) :=
          Finset.sum_congr rfl fun p _ => Finset.mul_sum _ _ _
      _ = _ := sum_reducedPairs_blocks P (fun d p => w a p *
          (mu d * τ a d * ∑ j ∈ J, sqTransform f (Cs a d j * (x p.1 * x p.2))))
  simp only [hrew]
  have hE : (2 * P + 1) ^ η = (2 * P + 1) ^ (η / 2) * (2 * P + 1) ^ (η / 2) := by
    rw [← Real.rpow_add (by linarith)]
    congr 1
    ring
  refine (hbl P hP rows _
    (A * (2 * K' * Cr) * (2 * P + 1) ^ (η / 2) * J.card * Wt * √V * √V') ?_).trans_eq ?_
  swap
  · rw [hE]
    ring
  intro i k hi hk
  have hD₁ : (1 : ℝ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
  have hD₂ : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
  obtain ⟨hL₁, hLb₁⟩ := hLb (2 * B) (2 * P / 2 ^ i) (by linarith)
    (by rw [le_div_iff₀ (by linarith)]; linarith)
  obtain ⟨hL₂, hLb₂⟩ := hLb (2 * B) (2 * P / 2 ^ k) (by linarith)
    (by rw [le_div_iff₀ (by linarith)]; linarith)
  set L₁ := Lb (2 * B) (2 * P / 2 ^ i)
  set L₂ := Lb (2 * B) (2 * P / 2 ^ k)
  set t' := max (t i k) 0 with ht'def
  have ht'0 : 0 ≤ t' := le_max_right _ _
  have ht' : t' * (√((2 : ℝ) ^ i * 2 ^ k) * √(L₁ * L₂)) ≤ Wt := by
    rcases le_total (t i k) 0 with h | h
    · simp only [t', max_eq_right h, zero_mul]
      exact hWt
    · simp only [t', max_eq_left h]
      rw [← mul_assoc]
      exact hW i k hi hk
  set E := Cr * (2 * P + 1) ^ (η / 2) with hEdef
  have hE0 : 0 ≤ E := by positivity
  set c := 2 * K' * (J.card * E) with hc
  have hc0 : 0 ≤ c := by positivity
  set U₁ := c * 2 ^ k * (L₁ * V) with hU₁
  set U₂ := c * 2 ^ i * (L₂ * V') with hU₂
  have hU₁0 : 0 ≤ U₁ := by positivity
  have hU₂0 : 0 ≤ U₂ := by positivity
  have hc₁ := card_divisorBlock_le' hK hD₁
  have hc₂ := card_divisorBlock_le' hK hD₂
  rw [← hK'] at hc₁ hc₂
  -- the two mean squares
  have hS₁ : ∀ τ' : ℝ, ∑ ρ ∈ rows ×ˢ divisorBlock ((2 : ℝ) ^ i) ×ˢ divisorBlock ((2 : ℝ) ^ k) ×ˢ
        J ×ˢ T, ‖∑ b ∈ S, (if ρ.2.1 ∣ b ∧ ρ.2.2.2.2 ∣ b then v b * familyEntry ρ.1 b else 0) *
          logCharacter τ' (x b)‖ ^ 2 ≤ U₁ := by
    intro τ'
    have e : ∀ (a d r : Ideal 𝓔), ∑ b ∈ S, (if d ∣ b ∧ r ∣ b then v b * familyEntry a b else 0) *
        logCharacter τ' (x b) =
        ∑ b ∈ S.filter (fun b => d ∣ b ∧ r ∣ b),
          (v b * logCharacter τ' (x b)) * familyEntry a b := by
      intro a d r
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp [mul_right_comm]
    have hr := hrow Lb hLb B P (2 ^ i) hB hD₁ hi rows hrows (fun b => v b * logCharacter τ' (x b))
    have hnv : ∑ b ∈ S, ‖v b * logCharacter τ' (x b)‖ ^ 2 = V := by
      simp only [norm_mul, norm_logCharacter, mul_one, hVdef]
    rw [hnv] at hr
    simp only [Finset.sum_product, e]
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    calc _ ≤ ((divisorBlock ((2 : ℝ) ^ k)).card : ℝ) * (J.card * (E * L₁ * V)) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hJ) (Nat.cast_nonneg _)
          exact hr
      _ ≤ (max K 0 * (2 * 2 ^ k)) * (J.card * (E * L₁ * V)) :=
          mul_le_mul_of_nonneg_right hc₂ (by positivity)
      _ = U₁ := by rw [← hK']; simp only [hU₁, hc]; ring
  have hS₂ : ∀ τ' : ℝ, ∑ ρ ∈ rows ×ˢ divisorBlock ((2 : ℝ) ^ i) ×ˢ divisorBlock ((2 : ℝ) ^ k) ×ˢ
        J ×ˢ T, ‖∑ b ∈ S, (if ρ.2.2.1 ∣ b ∧ ρ.2.2.2.2 ∣ b then v' b * familyEntry ρ.1 b else 0) *
          logCharacter τ' (x b)‖ ^ 2 ≤ U₂ := by
    intro τ'
    have e : ∀ (a d r : Ideal 𝓔), ∑ b ∈ S, (if d ∣ b ∧ r ∣ b then v' b * familyEntry a b else 0) *
        logCharacter τ' (x b) =
        ∑ b ∈ S.filter (fun b => d ∣ b ∧ r ∣ b),
          (v' b * logCharacter τ' (x b)) * familyEntry a b := by
      intro a d r
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun b _ => ?_
      split_ifs <;> simp [mul_right_comm]
    have hr := hrow Lb hLb B P (2 ^ k) hB hD₂ hk rows hrows
      (fun b => v' b * logCharacter τ' (x b))
    have hnv : ∑ b ∈ S, ‖v' b * logCharacter τ' (x b)‖ ^ 2 = V' := by
      simp only [norm_mul, norm_logCharacter, mul_one, hV'def]
    rw [hnv] at hr
    simp only [Finset.sum_product, e]
    simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    calc _ ≤ ((divisorBlock ((2 : ℝ) ^ i)).card : ℝ) * (J.card * (E * L₂ * V')) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hJ) (Nat.cast_nonneg _)
          exact hr
      _ ≤ (max K 0 * (2 * 2 ^ i)) * (J.card * (E * L₂ * V')) :=
          mul_le_mul_of_nonneg_right hc₁ (by positivity)
      _ = U₂ := by rw [← hK']; simp only [hU₂, hc]; ring
  have hsepr := hA (rows ×ˢ divisorBlock ((2 : ℝ) ^ i) ×ˢ divisorBlock ((2 : ℝ) ^ k) ×ˢ J ×ˢ T)
    S S (fun ρ b => if ρ.2.1 ∣ b ∧ ρ.2.2.2.2 ∣ b then v b * familyEntry ρ.1 b else 0)
    (fun ρ b => if ρ.2.2.1 ∣ b ∧ ρ.2.2.2.2 ∣ b then v' b * familyEntry ρ.1 b else 0) x x
    (fun ρ => Cs ρ.1 (ρ.2.1 * ρ.2.2.1) ρ.2.2.2.1) hx hx (fun ρ _ => hCs _ _ _) hU₁0 hU₂0
    hS₁ hS₂
  rw [hU₁, hU₂, sqrt_block_prod hc0 (by linarith) (by linarith) hL₁ hL₂ hV hV'] at hsepr
  simp only [Finset.sum_product] at hsepr
  calc _ ≤ ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock ((2 : ℝ) ^ k),
        t' * ∑ j ∈ J, ∑ r ∈ T, ‖∑ b ∈ S, ∑ b' ∈ S,
          (if d₁ ∣ b ∧ r ∣ b then v b * familyEntry a b else 0) *
            (if d₂ ∣ b' ∧ r ∣ b' then v' b' * familyEntry a b' else 0) *
              sqTransform f (Cs a (d₁ * d₂) j * (x b * x b'))‖ := by
        refine Finset.sum_le_sum fun a ha => (norm_sum_le _ _).trans
          (Finset.sum_le_sum fun d₁ hd₁ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun d₂ hd₂ => ?_))
        refine (norm_pair_block_le f S T hS hT d₁ d₂ J v v' (familyEntry a) (familyEntry a) x
          (Cs a (d₁ * d₂)) (mu (d₁ * d₂) * τ a (d₁ * d₂))).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => norm_nonneg _)
        rw [norm_mul]
        calc ‖mu (d₁ * d₂)‖ * ‖τ a (d₁ * d₂)‖ ≤ 1 * t i k :=
              mul_le_mul (norm_mu_le _) (ht a ha i k d₁ hd₁ d₂ hd₂) (norm_nonneg _) zero_le_one
          _ ≤ t' := by rw [one_mul]; exact le_max_left _ _
    _ = t' * ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock ((2 : ℝ) ^ i), ∑ d₂ ∈ divisorBlock ((2 : ℝ) ^ k),
        ∑ j ∈ J, ∑ r ∈ T, ‖∑ b ∈ S, ∑ b' ∈ S,
          (if d₁ ∣ b ∧ r ∣ b then v b * familyEntry a b else 0) *
            (if d₂ ∣ b' ∧ r ∣ b' then v' b' * familyEntry a b' else 0) *
              sqTransform f (Cs a (d₁ * d₂) j * (x b * x b'))‖ := by
        simp only [Finset.mul_sum]
    _ ≤ t' * (A * (c * √(2 ^ i * 2 ^ k) * √(L₁ * L₂) * √V * √V')) :=
        mul_le_mul_of_nonneg_left hsepr ht'0
    _ = A * (2 * K' * Cr) * (2 * P + 1) ^ (η / 2) * J.card *
          (t' * (√((2 : ℝ) ^ i * 2 ^ k) * √(L₁ * L₂))) * √V * √V' := by
        simp only [hc, hEdef]
        ring
    _ ≤ A * (2 * K' * Cr) * (2 * P + 1) ^ (η / 2) * J.card * Wt * √V * √V' := by
        gcongr

end Masullo.QRH.MeanSquare
