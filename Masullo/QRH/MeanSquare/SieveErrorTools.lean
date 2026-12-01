import Masullo.QRH.MeanSquare.SieveSeparation

/-!
# Elementary estimates for the five errors

Summing [§4, (12)](../../../docs/gl-sieve/report.md#eq-12) with the transposed bound in [§5, (13)](../../../docs/gl-sieve/report.md#eq-13) uses four estimates.

* the number of row blocks `size ⌊K⌋` is `O_ε(K^ε)` (`exists_size_floor_le`), and the block sum
  `Σ_B B^c` is `O_c(K^c)` for `c > 0` (`exists_sum_blocks_rpow_le`);
* the optimisation `q H_D ≤ 3 m P + 2 A y` for `q = min(m √D, A/√D)` and
  `H_D² ≤ (2P/D₁ + y)(2P/D₂ + y)` (`mul_sqrt_le`);
* a divisor of a coprime product splits uniquely (`sum_idealDivisors_mul_coprime`);
* ideals of norm in `[1, X]` fall into the dyadic blocks `divisorBlock (2^i)`,
  `i < size ⌊X⌋` (`sum_eq_sum_divisorBlock`).
-/

noncomputable section

open NumberField Ideal Finset

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

lemma two_pow_size_floor_le {X : ℝ} (hX : 1 ≤ X) :
    (2 : ℝ) ^ (Nat.size ⌊X⌋₊ - 1) ≤ X := by
  have h1 : 1 ≤ ⌊X⌋₊ := Nat.one_le_floor_iff _ |>.mpr hX
  have hs : Nat.size ⌊X⌋₊ - 1 < Nat.size ⌊X⌋₊ := by
    have : 0 < Nat.size ⌊X⌋₊ := Nat.size_pos.mpr h1
    omega
  have h2 : 2 ^ (Nat.size ⌊X⌋₊ - 1) ≤ ⌊X⌋₊ := Nat.lt_size.mp hs
  calc (2 : ℝ) ^ (Nat.size ⌊X⌋₊ - 1) = ((2 ^ (Nat.size ⌊X⌋₊ - 1) : ℕ) : ℝ) := by push_cast; rfl
    _ ≤ ⌊X⌋₊ := by exact_mod_cast h2
    _ ≤ X := Nat.floor_le (by linarith)

/-- The number of dyadic blocks up to `X` is `O_ε(X^ε)`. -/
theorem exists_size_floor_le {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ X : ℝ, 1 ≤ X → (Nat.size ⌊X⌋₊ : ℝ) ≤ C * X ^ ε := by
  refine ⟨1 + (ε * Real.log 2)⁻¹, by positivity, fun X hX => ?_⟩
  set n := Nat.size ⌊X⌋₊
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpow := two_pow_size_floor_le hX
  have hlog : ((n - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log X := by
    rw [← Real.log_pow]
    exact Real.log_le_log (by positivity) hpow
  have hXε : 1 ≤ X ^ ε := Real.one_le_rpow hX hε.le
  have hlr : Real.log X ≤ X ^ ε / ε := Real.log_le_rpow_div (by linarith) hε
  have hn : (n : ℝ) ≤ 1 + ((n - 1 : ℕ) : ℝ) := by
    have : n ≤ 1 + (n - 1) := by omega
    exact_mod_cast this
  have hk : ((n - 1 : ℕ) : ℝ) ≤ X ^ ε / ε / Real.log 2 := by
    rw [le_div_iff₀ hl2]
    linarith
  calc (n : ℝ) ≤ 1 + X ^ ε / ε / Real.log 2 := by linarith
    _ ≤ X ^ ε + (ε * Real.log 2)⁻¹ * X ^ ε := by
      have : X ^ ε / ε / Real.log 2 = (ε * Real.log 2)⁻¹ * X ^ ε := by
        field_simp
      linarith
    _ = _ := by ring

/-- `Σ_{i < size ⌊K⌋} (2^i)^c = O_c(K^c)` for `c > 0`. -/
theorem exists_sum_blocks_rpow_le {c : ℝ} (hc : 0 < c) :
    ∃ C ≥ (0 : ℝ), ∀ K : ℝ, 1 ≤ K →
      ∑ i ∈ range (Nat.size ⌊K⌋₊), ((2 : ℝ) ^ i) ^ c ≤ C * K ^ c := by
  set q : ℝ := (2 : ℝ) ^ c
  have hq : 1 < q := Real.one_lt_rpow (by norm_num) hc
  refine ⟨q / (q - 1), div_nonneg (by linarith) (by linarith), fun K hK => ?_⟩
  set n := Nat.size ⌊K⌋₊
  have hpos : 0 < n := Nat.size_pos.mpr (Nat.one_le_floor_iff _ |>.mpr hK)
  have hterm : ∀ i : ℕ, ((2 : ℝ) ^ i) ^ c = q ^ i := fun i => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
      Real.rpow_natCast]
  simp only [hterm]
  rw [geom_sum_eq hq.ne']
  have hqn : q ^ n = q * q ^ (n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  have hqK : q ^ (n - 1) ≤ K ^ c := by
    have h := two_pow_size_floor_le hK
    calc q ^ (n - 1) = ((2 : ℝ) ^ (n - 1)) ^ c := (hterm _).symm
      _ ≤ K ^ c := Real.rpow_le_rpow (by positivity) h hc.le
  rw [div_le_iff₀ (by linarith)]
  have : 0 ≤ K ^ c := by positivity
  calc q ^ n - 1 ≤ q * q ^ (n - 1) := by rw [hqn]; linarith
    _ ≤ q * K ^ c := by gcongr
    _ = q / (q - 1) * K ^ c * (q - 1) := by field_simp

/-- In the optimisation following [§5, (13)](../../../docs/gl-sieve/report.md#eq-13), `q √((x₁ + y)(x₂ + y)) ≤ 3 m P + 2 A y` for `q ≤ min(m √D, A/√D)`, `x_i = 2P/D_i`. -/
theorem mul_sqrt_le {q m A P y D₁ D₂ : ℝ} (hq : 0 ≤ q) (hm : 0 ≤ m) (hA : 0 ≤ A) (hP : 0 ≤ P)
    (hy : 0 ≤ y) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂) (hqm : q ≤ m * √(D₁ * D₂))
    (hqA : q ≤ A / √(D₁ * D₂)) :
    q * √((2 * P / D₁ + y) * (2 * P / D₂ + y)) ≤ 3 * (m * P) + 2 * (A * y) := by
  set D := D₁ * D₂
  have hD : 1 ≤ D := by nlinarith
  have hsD : 0 < √D := Real.sqrt_pos.mpr (by linarith)
  set x₁ := 2 * P / D₁
  set x₂ := 2 * P / D₂
  have hx₁ : 0 ≤ x₁ := by positivity
  have hx₂ : 0 ≤ x₂ := by positivity
  have hx₁P : x₁ ≤ 2 * P := div_le_self (by linarith) hD₁
  have hx₂P : x₂ ≤ 2 * P := div_le_self (by linarith) hD₂
  have hxx : √(x₁ * x₂) = 2 * P / √D := by
    have : x₁ * x₂ = (2 * P) ^ 2 / D := by simp only [x₁, x₂, D]; field_simp
    rw [this, Real.sqrt_div' _ (by linarith), Real.sqrt_sq (by linarith)]
  -- `√((x₁+y)(x₂+y)) ≤ √(x₁x₂) + √(y(x₁+x₂)) + y`
  have hsplit : √((x₁ + y) * (x₂ + y)) ≤ √(x₁ * x₂) + √(y * (x₁ + x₂)) + y := by
    rw [Real.sqrt_le_left (by positivity)]
    have h1 := Real.sq_sqrt (mul_nonneg hx₁ hx₂)
    have h2 := Real.sq_sqrt (mul_nonneg hy (add_nonneg hx₁ hx₂))
    have h3 := Real.sqrt_nonneg (x₁ * x₂)
    have h4 := Real.sqrt_nonneg (y * (x₁ + x₂))
    nlinarith [mul_nonneg h3 h4, mul_nonneg h3 hy, mul_nonneg h4 hy]
  have hq2 : q ^ 2 ≤ m * A := by
    have := mul_le_mul hqm hqA hq (by positivity)
    rw [show m * √D * (A / √D) = m * A by field_simp] at this
    nlinarith
  have hA1 : q * √(x₁ * x₂) ≤ 2 * (m * P) := by
    rw [hxx]
    calc q * (2 * P / √D) ≤ m * √D * (2 * P / √D) := by gcongr
      _ = 2 * (m * P) := by field_simp
  have hA3 : q * y ≤ A * y := by
    have : A / √D ≤ A := div_le_self hA (by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hD)
    nlinarith
  have hA2 : q * √(y * (x₁ + x₂)) ≤ m * P + A * y := by
    have hle : √(y * (x₁ + x₂)) ≤ √(4 * (P * y)) := Real.sqrt_le_sqrt (by nlinarith)
    have hs4 : √(4 * (P * y)) = 2 * √(P * y) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    -- `q · 2√(P y) ≤ 2 √(m A) √(P y) = 2 √((m P)(A y)) ≤ m P + A y`
    have hqs : q ≤ √(m * A) := Real.le_sqrt_of_sq_le hq2
    have hprod : √(m * A) * √(P * y) = √((m * P) * (A * y)) := by
      rw [← Real.sqrt_mul (by positivity)]; ring_nf
    have hamgm : 2 * √((m * P) * (A * y)) ≤ m * P + A * y := by
      rw [Real.sqrt_mul (by positivity)]
      have h1 := Real.sq_sqrt (show 0 ≤ m * P by positivity)
      have h2 := Real.sq_sqrt (show 0 ≤ A * y by positivity)
      nlinarith [sq_nonneg (√(m * P) - √(A * y))]
    calc q * √(y * (x₁ + x₂)) ≤ q * (2 * √(P * y)) := by rw [← hs4]; gcongr
      _ ≤ √(m * A) * (2 * √(P * y)) := by gcongr
      _ = 2 * √((m * P) * (A * y)) := by rw [← hprod]; ring
      _ ≤ _ := hamgm
  calc q * √((x₁ + y) * (x₂ + y)) ≤ q * (√(x₁ * x₂) + √(y * (x₁ + x₂)) + y) := by gcongr
    _ = q * √(x₁ * x₂) + q * √(y * (x₁ + x₂)) + q * y := by ring
    _ ≤ _ := by linarith

/-- For coprime `b, c`, the divisors of `b c` are the products `d₁ d₂`, `d₁ ∣ b`, `d₂ ∣ c`. -/
theorem sum_idealDivisors_mul_coprime {b c : Ideal 𝓔} (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (h : IsCoprime b c) {M : Type*} [AddCommMonoid M] (F : Ideal 𝓔 → M) :
    ∑ d ∈ idealDivisors (b * c), F d =
      ∑ d₁ ∈ idealDivisors b, ∑ d₂ ∈ idealDivisors c, F (d₁ * d₂) := by
  have hbc : b * c ≠ ⊥ := mul_ne_zero hb hc
  have htop : b ⊔ c = ⊤ := Ideal.isCoprime_iff_sup_eq.mp h
  -- `d₁ = d₁ d₂ ⊔ b` for `b ≤ d₁` and `c ≤ d₂`
  have key : ∀ {d₁ d₂ x y : Ideal 𝓔}, x ⊔ y = ⊤ → x ≤ d₁ → y ≤ d₂ → d₁ = d₁ * d₂ ⊔ x :=
    fun {d₁ d₂ x y} hxy hx hy => by
      refine le_antisymm ?_ (sup_le (Ideal.mul_le_inf.trans inf_le_left) hx)
      have h2 : d₂ ⊔ x = ⊤ := eq_top_iff.mpr
        (hxy.symm.le.trans (sup_le le_sup_right (hy.trans le_sup_left)))
      calc d₁ = d₁ * (d₂ ⊔ x) := by rw [h2, Ideal.mul_top]
        _ = d₁ * d₂ ⊔ d₁ * x := Ideal.mul_sup _ _ _
        _ ≤ d₁ * d₂ ⊔ x := sup_le_sup_left (Ideal.mul_le_inf.trans inf_le_right) _
  have mle : ∀ I J : Ideal 𝓔, I * J ≤ I := fun _ _ => Ideal.mul_le_inf.trans inf_le_left
  have mre : ∀ I J : Ideal 𝓔, I * J ≤ J := fun _ _ => Ideal.mul_le_inf.trans inf_le_right
  rw [← Finset.sum_product']
  refine (Finset.sum_nbij' (fun p => p.1 * p.2) (fun d => (d ⊔ b, d ⊔ c)) ?_ ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_product, mem_idealDivisors hb,
      mem_idealDivisors hc] at hp
    rw [mem_idealDivisors hbc]
    exact mul_dvd_mul hp.1 hp.2
  · intro d hd
    simp only [Finset.mem_product, mem_idealDivisors hb, mem_idealDivisors hc,
      Ideal.dvd_iff_le]
    exact ⟨le_sup_right, le_sup_right⟩
  · intro p hp
    simp only [Finset.mem_product, mem_idealDivisors hb,
      mem_idealDivisors hc, Ideal.dvd_iff_le] at hp
    have e1 := key htop hp.1 hp.2
    have e2 := key (sup_comm b c ▸ htop) hp.2 hp.1
    rw [mul_comm] at e2
    exact Prod.ext e1.symm e2.symm
  · intro d hd
    rw [mem_idealDivisors hbc, Ideal.dvd_iff_le] at hd
    simp only
    refine le_antisymm ?_ ?_
    · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      exact sup_le (sup_le (mle _ _) (mle _ _)) (sup_le (mre _ _) hd)
    · have e : d = b * d ⊔ d * c := by
        rw [mul_comm b d, ← Ideal.mul_sup, htop, Ideal.mul_top]
      have h1 : b * d ≤ (d ⊔ b) * (d ⊔ c) := Ideal.mul_mono le_sup_right le_sup_left
      have h2 : d * c ≤ (d ⊔ b) * (d ⊔ c) := Ideal.mul_mono le_sup_left le_sup_right
      calc d = b * d ⊔ d * c := e
        _ ≤ (d ⊔ b) * (d ⊔ c) := sup_le h1 h2
  · intro _ _; rfl

lemma mem_divisorBlock_two_pow_iff {d : Ideal 𝓔} (hd : 1 ≤ absNorm d) (i : ℕ) :
    d ∈ divisorBlock ((2 : ℝ) ^ i) ↔ Nat.log 2 (absNorm d) = i := by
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
theorem sum_eq_sum_divisorBlock {S : Finset (Ideal 𝓔)} {X : ℝ}
    (hS : ∀ d ∈ S, 1 ≤ absNorm d ∧ (absNorm d : ℝ) ≤ X) {M : Type*} [AddCommMonoid M]
    (f : Ideal 𝓔 → M) :
    ∑ d ∈ S, f d = ∑ i ∈ range (Nat.size ⌊X⌋₊),
      ∑ d ∈ S.filter (· ∈ divisorBlock ((2 : ℝ) ^ i)), f d := by
  classical
  have hmaps : ∀ d ∈ S, Nat.log 2 (absNorm d) ∈ range (Nat.size ⌊X⌋₊) := fun d hd => by
    rw [Finset.mem_range, Nat.lt_size]
    refine (Nat.pow_log_le_self 2 (by have := (hS d hd).1; omega)).trans ?_
    exact Nat.le_floor (hS d hd).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr ?_ fun _ _ => rfl
  exact Finset.filter_congr fun d hd => (mem_divisorBlock_two_pow_iff (hS d hd).1 i).symm

end Masullo.QRH.MeanSquare
