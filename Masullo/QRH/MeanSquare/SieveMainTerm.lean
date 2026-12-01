import Masullo.QRH.MeanSquare.SieveDivisorSums
import Masullo.QRH.MeanSquare.SieveSlice
import Masullo.QRH.MeanSquare.SieveLocal

/-!
# Cancellation and estimation of the main terms

After summing the row blocks in [§5, (14)](../../../docs/gl-sieve/report.md#eq-14), the dual main term
`T` and the direct main term `T'` of a reduced pair `(b, c)` are Euler products times a row sum
of `ψ(a) = Ψ(a) N(a)^{-1/2}`, `Ψ = χ_{bc}` (`sum_mainDual_eq`, `sum_mainDirect_eq`). The two
weights have the same zero mode (`zeroMode_dualWeight`), and `Ψ(p)² = 1` at the primes of
`s g` turns the dual Euler factors at `s` into those of the direct side. What remains is the
difference on the left of (14), which equals its crossing sum on the right (`bracket_eq`). On a reduced pair its kernel separates in
`b` and `c` (`sum_mainDiff_eq`). Möbius over `r ∣ (b, c)` and the full-cutoff bound on the rows
`h` with `N h ≤ K < N(h d)` give the [main-term bound after (14)](../../../docs/gl-sieve/report.md#eq-14) (`sum_norm_pairForm_le`, `mainBound`).
-/

noncomputable section

open NumberField Ideal Finset UniqueFactorizationMonoid
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

/-- `d ↦ N(d)^{-1/2}`. -/
def invSqrtNorm : Ideal 𝓔 →* ℂ where
  toFun d := ((√(absNorm d : ℝ))⁻¹ : ℝ)
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv,
      Complex.ofReal_mul]

/-- `d ↦ N(d)^{-1}`. -/
def invNorm : Ideal 𝓔 →* ℂ where
  toFun d := ((absNorm d : ℝ)⁻¹ : ℝ)
  map_one' := by simp
  map_mul' x y := by simp only [map_mul, Nat.cast_mul, mul_inv, Complex.ofReal_mul]

lemma invSqrtNorm_apply (d : Ideal 𝓔) : invSqrtNorm d = ((√(absNorm d : ℝ))⁻¹ : ℝ) := rfl

lemma invNorm_apply (d : Ideal 𝓔) : invNorm d = ((absNorm d : ℝ)⁻¹ : ℝ) := rfl

lemma invSqrtNorm_sq (d : Ideal 𝓔) : invSqrtNorm d ^ 2 = invNorm d := by
  rw [invSqrtNorm_apply, invNorm_apply, ← Complex.ofReal_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- `ψ(d) = χ(d) N(d)^{-1/2}`. -/
def halfChar (χ : Ideal 𝓔 →*₀ ℂ) : Ideal 𝓔 →* ℂ := χ.toMonoidHom * invSqrtNorm

lemma halfChar_apply (χ : Ideal 𝓔 →*₀ ℂ) (d : Ideal 𝓔) : halfChar χ d = χ d * invSqrtNorm d :=
  rfl

/-- `Φ(x) = Σ_{d ∣ x} μ(d)/N(d)`, which is `∏_{p ∣ x} (1 - 1/N p)` for squarefree `x`. -/
def eulerPhi (x : Ideal 𝓔) : ℂ := ∑ d ∈ idealDivisors x, mu d * invNorm d

private lemma pos_absNorm' {a : Ideal 𝓔} (h : a ≠ ⊥) : (0 : ℝ) < absNorm a :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by rw [Ne, absNorm_eq_zero_iff]; exact h))

private lemma real_term {M x y z a b dd : ℝ} (hM : 0 < M) (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ha : 0 < a) (hb : 0 < b) (hd : 0 < dd) :
    M / (x * √(y * z)) * (√(x * y * z / M / (a * b)) / dd) =
      √M * (√x)⁻¹ * (√a)⁻¹ * (√b)⁻¹ * dd⁻¹ := by
  have h1 : √(x * y * z / M / (a * b)) = √x * √y * √z / (√M * (√a * √b)) := by
    rw [Real.sqrt_div' _ (by positivity), Real.sqrt_div' _ hM.le, Real.sqrt_mul (by positivity),
      Real.sqrt_mul hx.le, Real.sqrt_mul ha.le, div_div]
  rw [h1, Real.sqrt_mul hy.le]
  have hM' : M = √M * √M := (Real.mul_self_sqrt hM.le).symm
  have hx' : x = √x * √x := (Real.mul_self_sqrt hx.le).symm
  have hsM : 0 < √M := Real.sqrt_pos.mpr hM
  have hsx : 0 < √x := Real.sqrt_pos.mpr hx
  have : 0 < √y := Real.sqrt_pos.mpr hy
  have : 0 < √z := Real.sqrt_pos.mpr hz
  have : 0 < √a := Real.sqrt_pos.mpr ha
  have : 0 < √b := Real.sqrt_pos.mpr hb
  conv_lhs => rw [hM', hx']
  field_simp
  rw [Real.sqrt_sq hsx.le, Real.sqrt_sq hsM.le]
  ring

/-- One term of the dual main sum. -/
lemma dualCoeff_mul_term (D : BlockData) (hM : 0 < D.M) {b c e a₁ a₂ d : Ideal 𝓔} (hb : b ≠ ⊥)
    (hc : c ≠ ⊥) (he : e ≠ ⊥) (ha₁ : a₁ ≠ ⊥) (ha₂ : a₂ ≠ ⊥) (hd : d ≠ ⊥) (t : ℂ) :
    D.dualCoeff b c e a₁ a₂ * (mu d * (((D.dualV b c e a₁ a₂ / absNorm d : ℝ) : ℂ) * t)) =
      t * (√D.M : ℝ) * (mu e * halfChar (eisensteinQuadraticCharacter (b * c)) e) *
        halfChar (eisensteinQuadraticCharacter (b * c)) a₁ *
        halfChar (eisensteinQuadraticCharacter (b * c)) a₂ * (mu d * invNorm d) := by
  have hr := real_term hM (pos_absNorm' he) (pos_absNorm' hb) (pos_absNorm' hc)
    (pos_absNorm' ha₁) (pos_absNorm' ha₂) (pos_absNorm' hd)
  have hr' := congrArg Complex.ofReal hr
  simp only [BlockData.dualCoeff, BlockData.dualV, halfChar_apply, invSqrtNorm_apply,
    invNorm_apply, map_mul, Nat.cast_mul] at hr' ⊢
  push_cast at hr' ⊢
  linear_combination (mu e * mu d * t * eisensteinQuadraticCharacter (b * c) e *
    eisensteinQuadraticCharacter (b * c) a₁ * eisensteinQuadraticCharacter (b * c) a₂) * hr'

lemma ne_bot_of_mem_idealDivisors {n d : Ideal 𝓔} (hn : n ≠ ⊥) (hd : d ∈ idealDivisors n) :
    d ≠ ⊥ := by
  rintro rfl
  rw [mem_idealDivisors hn, ← zero_eq_bot, zero_dvd_iff, zero_eq_bot] at hd
  exact hn hd

lemma ne_bot_of_mem_sieveIdeals {X : ℝ} {a : Ideal 𝓔} (ha : a ∈ sieveIdeals (span {72}) X) :
    a ≠ ⊥ := by
  classical
  simp only [sieveIdeals, Finset.mem_filter] at ha
  exact ha.2.1.ne_zero

lemma sixRad_ne_bot : sixRad ≠ ⊥ := sixRad_squarefree.ne_zero

@[simp] lemma block_W (W : 𝓢(ℝ, ℂ)) (M N K δ : ℝ) (g : Ideal 𝓔) (i : ℕ) :
    (block W M N K δ g i).W = W := rfl
@[simp] lemma block_M (W : 𝓢(ℝ, ℂ)) (M N K δ : ℝ) (g : Ideal 𝓔) (i : ℕ) :
    (block W M N K δ g i).M = M := rfl
@[simp] lemma block_g (W : 𝓢(ℝ, ℂ)) (M N K δ : ℝ) (g : Ideal 𝓔) (i : ℕ) :
    (block W M N K δ g i).g = g := rfl

/-- `Σ_B T`: the dual main term summed over the blocks. -/
theorem sum_mainDual_eq (W : 𝓢(ℝ, ℂ)) {M K : ℝ} (N δ : ℝ) {g b c : Ideal 𝓔} (hM : 0 < M)
    (hK : 1 ≤ K) (hb : b ≠ ⊥) (hc : c ≠ ⊥) (hg : g ≠ ⊥) :
    ∑ i ∈ range (Nat.size ⌊K⌋₊), (block W M N K δ g i).mainDual b c =
      zeroMode (dualWeight W) * (√M : ℝ) *
        (∑ e ∈ idealDivisors (sixRad * g),
          mu e * halfChar (eisensteinQuadraticCharacter (b * c)) e) *
        (∑ a ∈ idealDivisors sixRad, halfChar (eisensteinQuadraticCharacter (b * c)) a) *
        (∑ a ∈ sieveIdeals (span {72}) K, halfChar (eisensteinQuadraticCharacter (b * c)) a) *
        ∑ d ∈ idealDivisors (b * c), mu d * invNorm d := by
  set ψ := halfChar (eisensteinQuadraticCharacter (b * c))
  set U := ∑ d ∈ idealDivisors (b * c), mu d * invNorm d
  have hsg : sixRad * g ≠ ⊥ := mul_ne_zero sixRad_ne_bot hg
  have hbc : b * c ≠ ⊥ := mul_ne_zero hb hc
  have hi : ∀ i, (block W M N K δ g i).mainDual b c =
      zeroMode (dualWeight W) * (√M : ℝ) * (∑ e ∈ idealDivisors (sixRad * g), mu e * ψ e) *
        (∑ a ∈ idealDivisors sixRad, ψ a) * (∑ a ∈ (block W M N K δ g i).rows, ψ a) * U := by
    intro i
    simp only [BlockData.mainDual, BlockData.dualSum,
      Finset.filter_true_of_mem (fun _ _ => trivial), block_W, block_g]
    have ht : ∀ e ∈ idealDivisors (sixRad * g), ∀ a₁ ∈ idealDivisors sixRad,
        ∀ a₂ ∈ (block W M N K δ g i).rows,
        (block W M N K δ g i).dualCoeff b c e a₁ a₂ * ∑ d ∈ idealDivisors (b * c),
          mu d * ((((block W M N K δ g i).dualV b c e a₁ a₂ / absNorm d : ℝ) : ℂ) *
            zeroMode (dualWeight W)) =
        zeroMode (dualWeight W) * (√M : ℝ) * (mu e * ψ e) * ψ a₁ * ψ a₂ * U := by
      intro e he a₁ ha₁ a₂ ha₂
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun d hd => ?_
      exact dualCoeff_mul_term (block W M N K δ g i) hM hb hc
        (ne_bot_of_mem_idealDivisors hsg he) (ne_bot_of_mem_idealDivisors sixRad_ne_bot ha₁)
        (ne_bot_of_mem_sieveIdeals (Finset.mem_filter.mp ha₂).1)
        (ne_bot_of_mem_idealDivisors hbc hd) _
    rw [Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun a₁ ha₁ =>
      Finset.sum_congr rfl fun a₂ ha₂ => ht e he a₁ ha₁ a₂ ha₂]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
  rw [Finset.sum_congr rfl fun i _ => hi i, ← Finset.sum_mul, ← Finset.mul_sum,
    sum_range_rows W M N K δ g hK]

open Classical in
/-- `Σ_B T'`: the direct main term summed over the blocks. -/
theorem sum_mainDirect_eq (W : 𝓢(ℝ, ℂ)) {M K : ℝ} (N δ : ℝ) {g b c : Ideal 𝓔}
    (hK : 1 ≤ K) (hb : b ≠ ⊥) (hc : c ≠ ⊥) (hg : g ≠ ⊥) :
    ∑ i ∈ range (Nat.size ⌊K⌋₊), (block W M N K δ g i).mainDirect b c =
      zeroMode (directWeight W) * (√M : ℝ) *
        (∑ d ∈ idealDivisors (sixRad * g * (b * c)), mu d * invNorm d) *
        ∑ a ∈ (sieveIdeals (span {72}) K).filter (IsCoprime · g),
          halfChar (eisensteinQuadraticCharacter (b * c)) a := by
  classical
  set ψ := halfChar (eisensteinQuadraticCharacter (b * c))
  set U := ∑ d ∈ idealDivisors (sixRad * g * (b * c)), mu d * invNorm d
  have hn : sixRad * g * (b * c) ≠ ⊥ :=
    mul_ne_zero (mul_ne_zero sixRad_ne_bot hg) (mul_ne_zero hb hc)
  have hi : ∀ i, (block W M N K δ g i).mainDirect b c =
      zeroMode (directWeight W) * (√M : ℝ) * U *
        ∑ a ∈ (block W M N K δ g i).rows, if IsCoprime a g then ψ a else 0 := by
    intro i
    rw [BlockData.mainDirect, BlockData.directSum, Finset.sum_filter]
    simp only [Finset.filter_true, block_W, block_g, block_M]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    split_ifs with hag
    · have ha0 := ne_bot_of_mem_sieveIdeals (Finset.mem_filter.mp ha).1
      simp only [U, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 := ne_bot_of_mem_idealDivisors hn hd
      have hr : √(M / absNorm a) / absNorm d =
          √M * (√(absNorm a : ℝ))⁻¹ * ((absNorm d : ℝ))⁻¹ := by
        rw [Real.sqrt_div' _ (Nat.cast_nonneg _)]
        ring
      simp only [ψ, hr, halfChar_apply, invSqrtNorm_apply, invNorm_apply]
      push_cast
      ring
    · simp
  rw [Finset.sum_congr rfl fun i _ => hi i, ← Finset.mul_sum, sum_range_rows W M N K δ g hK,
    ← Finset.sum_filter]

/-! ### Euler products -/

/-- `Σ_{d ∣ xy} μ(d) φ(d)` splits over a coprime squarefree product. -/
lemma sum_mu_mul_coprime {x y : Ideal 𝓔} (hx : Squarefree x) (hy : Squarefree y)
    (h : IsCoprime x y) (φ : Ideal 𝓔 →* ℂ) :
    ∑ d ∈ idealDivisors (x * y), mu d * φ d =
      (∑ d ∈ idealDivisors x, mu d * φ d) * ∑ d ∈ idealDivisors y, mu d * φ d := by
  rw [sum_idealDivisors_mu_eq_prod (squarefree_mul_iff.mpr ⟨h.isRelPrime, hx, hy⟩),
    sum_idealDivisors_mu_eq_prod hx, sum_idealDivisors_mu_eq_prod hy,
    prod_normalizedFactors_mul hx.ne_zero hy.ne_zero h]

lemma eulerPhi_mul {x y : Ideal 𝓔} (hx : Squarefree x) (hy : Squarefree y) (h : IsCoprime x y) :
    eulerPhi (x * y) = eulerPhi x * eulerPhi y :=
  sum_mu_mul_coprime hx hy h invNorm

/-- `(1 - ψ p)(1 + ψ p) = 1 - 1/N p` when `χ(p)² = 1` at every prime `p ∣ j`. -/
lemma sum_mu_halfChar_mul_sum {j : Ideal 𝓔} (hj : Squarefree j) (χ : Ideal 𝓔 →*₀ ℂ)
    (hχ : ∀ p ∈ (normalizedFactors j).toFinset, χ p ^ 2 = 1) :
    (∑ e ∈ idealDivisors j, mu e * halfChar χ e) * (∑ a ∈ idealDivisors j, halfChar χ a) =
      eulerPhi j := by
  rw [eulerPhi, sum_idealDivisors_mu_eq_prod hj, sum_idealDivisors_eq_prod hj,
    sum_idealDivisors_mu_eq_prod hj, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h2 : halfChar χ p ^ 2 = invNorm p := by
    rw [halfChar_apply, mul_pow, hχ p hp, one_mul, invSqrtNorm_sq]
  linear_combination -h2

lemma norm_eulerPhi_le {x : Ideal 𝓔} (hx : Squarefree x) : ‖eulerPhi x‖ ≤ 1 := by
  rw [eulerPhi, sum_idealDivisors_mu_eq_prod hx, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun p hp => ?_
  have hp0 : p ≠ ⊥ := (prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero
  have h1 : (1 : ℝ) ≤ absNorm p := by
    have : absNorm p ≠ 0 := by rw [Ne, absNorm_eq_zero_iff]; exact hp0
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  rw [invNorm_apply, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, abs_le]
  have h0 : 0 < (absNorm p : ℝ)⁻¹ := by positivity
  have h1' : (absNorm p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
  constructor <;> linarith

/-! ### The pair character -/

/-- `Ψ(p)² = 1` at every nonzero ideal prime to `b c`, including `p = λ`. -/
lemma pairCharacter_sq (quad : DeloupTuraevTheorem1) {b c p : Ideal 𝓔} (h : IsReducedPair b c)
    (hp : p ≠ ⊥) (hcop : IsCoprime p (b * c)) :
    eisensteinQuadraticCharacter (b * c) p ^ 2 = 1 := by
  rw [eisensteinQuadraticCharacter_of_good h.starred.1]
  exact quadraticIdealCharacter_sq _ hp (by rwa [quadraticConductor_pair quad h])

lemma pairCharacter_sq_of_mem {quad : DeloupTuraevTheorem1} {b c j : Ideal 𝓔}
    (h : IsReducedPair b c) (hj : IsCoprime j (b * c)) :
    ∀ p ∈ (normalizedFactors j).toFinset, eisensteinQuadraticCharacter (b * c) p ^ 2 = 1 :=
  fun p hp => pairCharacter_sq quad h
    (prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)).ne_zero
    (hj.of_isCoprime_of_dvd_left (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hp)))

/-! ### The difference of Euler products -/

open Classical in
/-- Splitting `a = h d` in [§5, (14)](../../../docs/gl-sieve/report.md#eq-14) leaves the negative sum over rows with `N h ≤ K < N(h d)`. -/
theorem bracket_eq {g : Ideal 𝓔} (hg : Starred g) (K : ℝ) (χ : Ideal 𝓔 →*₀ ℂ)
    (hχ : ∀ p ∈ (normalizedFactors g).toFinset, χ p ^ 2 = 1) :
    (∑ e ∈ idealDivisors g, mu e * halfChar χ e) *
        (∑ a ∈ sieveIdeals (span {72}) K, halfChar χ a) -
      eulerPhi g * ∑ a ∈ (sieveIdeals (span {72}) K).filter (IsCoprime · g), halfChar χ a =
    -((∑ e ∈ idealDivisors g, mu e * halfChar χ e) *
      ∑ d ∈ idealDivisors g, halfChar χ d * ∑ h ∈ (sieveIdeals (span {72}) K).filter
        (fun h => IsCoprime h g ∧ K < (absNorm (h * d) : ℝ)), halfChar χ h) := by
  have hsplit : ∀ d, ∑ a ∈ (sieveIdeals (span {72}) K).filter (IsCoprime · g), halfChar χ a =
      ∑ h ∈ (sieveIdeals (span {72}) K).filter
          (fun h => IsCoprime h g ∧ (absNorm (h * d) : ℝ) ≤ K), halfChar χ h +
        ∑ h ∈ (sieveIdeals (span {72}) K).filter
          (fun h => IsCoprime h g ∧ K < (absNorm (h * d) : ℝ)), halfChar χ h := by
    intro d
    rw [← Finset.sum_filter_add_sum_filter_not ((sieveIdeals (span {72}) K).filter (IsCoprime · g))
      (fun h => (absNorm (h * d) : ℝ) ≤ K), Finset.filter_filter, Finset.filter_filter]
    simp only [not_le]
  have hd : ∀ d ∈ idealDivisors g,
      ∑ h ∈ (sieveIdeals (span {72}) K).filter
          (fun h => IsCoprime h g ∧ (absNorm (h * d) : ℝ) ≤ K), halfChar χ (h * d) -
        halfChar χ d * ∑ a ∈ (sieveIdeals (span {72}) K).filter (IsCoprime · g), halfChar χ a =
      -(halfChar χ d * ∑ h ∈ (sieveIdeals (span {72}) K).filter
          (fun h => IsCoprime h g ∧ K < (absNorm (h * d) : ℝ)), halfChar χ h) := by
    intro d _
    rw [hsplit d]
    simp only [map_mul, ← Finset.sum_mul]
    ring
  have key : ∑ d ∈ idealDivisors g, ∑ h ∈ (sieveIdeals (span {72}) K).filter
        (fun h => IsCoprime h g ∧ (absNorm (h * d) : ℝ) ≤ K), halfChar χ (h * d) -
      (∑ a ∈ idealDivisors g, halfChar χ a) *
        ∑ a ∈ (sieveIdeals (span {72}) K).filter (IsCoprime · g), halfChar χ a =
      -∑ d ∈ idealDivisors g, halfChar χ d * ∑ h ∈ (sieveIdeals (span {72}) K).filter
        (fun h => IsCoprime h g ∧ K < (absNorm (h * d) : ℝ)), halfChar χ h := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hd
  rw [← sum_mu_halfChar_mul_sum hg.2 χ hχ, sum_sieveIdeals_split hg K]
  linear_combination (∑ e ∈ idealDivisors g, mu e * halfChar χ e) * key

/-! ### The main difference of a reduced pair -/

lemma away_of_mem_idealDivisors {g d : Ideal 𝓔} (hg : AwayFromSix g) (hd : d ∈ idealDivisors g) :
    AwayFromSix d :=
  away_of_dvd hg ((mem_idealDivisors hg.1).mp hd)

lemma starred_of_mem_sieveIdeals' {X : ℝ} {a : Ideal 𝓔} (ha : a ∈ sieveIdeals (span {72}) X) :
    Starred a := by
  obtain ⟨-, hsq, hcop⟩ := mem_sieveIdeals'.mp ha
  exact ⟨⟨hsq.ne_zero, hcop.of_isCoprime_of_dvd_right
    (span_singleton_dvd_span_singleton_iff_dvd.mpr ⟨12, by norm_num⟩)⟩, hsq⟩

open Classical in
/-- Restoring the common factor in [§5, (14)](../../../docs/gl-sieve/report.md#eq-14) gives `Σ_B (T - T')` for a reduced pair `(b, c)` prime to `g`. -/
theorem sum_mainDiff_eq (quad : DeloupTuraevTheorem1) (W : 𝓢(ℝ, ℂ)) {M K : ℝ} (N δ : ℝ)
    {g b c : Ideal 𝓔} (hM : 0 < M) (hK : 1 ≤ K) (h : IsReducedPair b c) (hg : Starred g)
    (hbg : IsCoprime b g) (hcg : IsCoprime c g) :
    ∑ i ∈ range (Nat.size ⌊K⌋₊),
        ((block W M N K δ g i).mainDual b c - (block W M N K δ g i).mainDirect b c) =
      -(zeroMode (directWeight W) * (√M : ℝ) * eulerPhi sixRad) *
        ∑ e ∈ idealDivisors g, ∑ d ∈ idealDivisors g, ∑ x ∈ (sieveIdeals (span {72}) K).filter
          (fun x => IsCoprime x g ∧ K < (absNorm (x * d) : ℝ)),
          mu e * invSqrtNorm (x * (d * e)) * (eulerPhi b * familyEntry (x * (d * e)) b) *
            (eulerPhi c * familyEntry (x * (d * e)) c) := by
  set Ψ := eisensteinQuadraticCharacter (b * c)
  have hb0 : b ≠ ⊥ := h.left.1.1
  have hc0 : c ≠ ⊥ := h.right.1.1
  have hg0 : g ≠ ⊥ := hg.1.1
  have hgbc : IsCoprime g (b * c) := IsCoprime.mul_right hbg.symm hcg.symm
  have hsbc : IsCoprime sixRad (b * c) := (isCoprime_sixRad h.starred.1).symm
  have hsg : IsCoprime sixRad g := (isCoprime_sixRad hg.1).symm
  have hsgsq : Squarefree (sixRad * g) :=
    squarefree_mul_iff.mpr ⟨hsg.isRelPrime, sixRad_squarefree, hg.2⟩
  have hE : ∑ e ∈ idealDivisors (sixRad * g), mu e * halfChar Ψ e =
      (∑ e ∈ idealDivisors sixRad, mu e * halfChar Ψ e) *
        ∑ e ∈ idealDivisors g, mu e * halfChar Ψ e :=
    sum_mu_mul_coprime sixRad_squarefree hg.2 hsg _
  have hΦ : eulerPhi (sixRad * g * (b * c)) =
      eulerPhi sixRad * eulerPhi g * (eulerPhi b * eulerPhi c) := by
    rw [eulerPhi_mul hsgsq h.starred.2 (hsbc.mul_left hgbc),
      eulerPhi_mul sixRad_squarefree hg.2 hsg,
      eulerPhi_mul h.left.2 h.right.2 h.coprime]
  have hEA := sum_mu_halfChar_mul_sum sixRad_squarefree Ψ
    (pairCharacter_sq_of_mem (quad := quad) h hsbc)
  have hbr := bracket_eq hg K Ψ (pairCharacter_sq_of_mem (quad := quad) h hgbc)
  have hT : (∑ e ∈ idealDivisors g, mu e * halfChar Ψ e) *
        (∑ d ∈ idealDivisors g, halfChar Ψ d * ∑ x ∈ (sieveIdeals (span {72}) K).filter
          (fun x => IsCoprime x g ∧ K < (absNorm (x * d) : ℝ)), halfChar Ψ x) *
        (eulerPhi b * eulerPhi c) =
      ∑ e ∈ idealDivisors g, ∑ d ∈ idealDivisors g, ∑ x ∈ (sieveIdeals (span {72}) K).filter
          (fun x => IsCoprime x g ∧ K < (absNorm (x * d) : ℝ)),
          mu e * invSqrtNorm (x * (d * e)) * (eulerPhi b * familyEntry (x * (d * e)) b) *
            (eulerPhi c * familyEntry (x * (d * e)) c) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d hd => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxa : AwayFromSix (x * (d * e)) :=
      (starred_of_mem_sieveIdeals' (Finset.mem_filter.mp hx).1).1.mul
        ((away_of_mem_idealDivisors hg.1 hd).mul (away_of_mem_idealDivisors hg.1 he))
    have hΨ : Ψ (x * (d * e)) = familyEntry (x * (d * e)) b * familyEntry (x * (d * e)) c :=
      eisensteinQuadraticCharacter_mul h.left.1 h.right.1 hxa
    have hψ : halfChar Ψ e * (halfChar Ψ d * halfChar Ψ x) = halfChar Ψ (x * (d * e)) := by
      rw [← map_mul, ← map_mul]
      ring_nf
    calc _ = mu e * (halfChar Ψ e * (halfChar Ψ d * halfChar Ψ x)) * (eulerPhi b * eulerPhi c) := by
          ring
      _ = _ := by
          rw [hψ, halfChar_apply, hΨ]
          ring
  rw [Finset.sum_sub_distrib, sum_mainDual_eq W N δ hM hK hb0 hc0 hg0,
    sum_mainDirect_eq W N δ hK hb0 hc0 hg0, zeroMode_dualWeight, hE,
    show ∑ d ∈ idealDivisors (sixRad * g * (b * c)), mu d * invNorm d =
      eulerPhi (sixRad * g * (b * c)) from rfl,
    show ∑ d ∈ idealDivisors (b * c), mu d * invNorm d = eulerPhi (b * c) from rfl, hΦ,
    eulerPhi_mul h.left.2 h.right.2 h.coprime, ← hT]
  linear_combination
    (zeroMode (directWeight W) * (√M : ℝ) * (eulerPhi b * eulerPhi c) *
      (∑ e ∈ idealDivisors g, mu e * halfChar Ψ e) *
      ∑ a ∈ sieveIdeals (span {72}) K, halfChar Ψ a) * hEA +
    (zeroMode (directWeight W) * (√M : ℝ) * (eulerPhi b * eulerPhi c) * eulerPhi sixRad) * hbr

/-! ### The estimate for the crossing sum -/

lemma absNorm_le_of_dvd {r b : Ideal 𝓔} (hb : b ≠ ⊥) (h : r ∣ b) : absNorm r ≤ absNorm b :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero (by rwa [Ne, absNorm_eq_zero_iff]))
    (absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp h))

open Classical in
/-- One divisor pair `(d, e)`: Möbius over `r ∣ (b, c)` and the full-cutoff bound on the rows
`H`, keeping each signed column sum together. -/
theorem sum_norm_pairForm_le {N K Lb : ℝ} {g : Ideal 𝓔} {u : QuadraticFamilyClass}
    {z : Ideal 𝓔 → ℂ} (hP : 0 ≤ N / absNorm g) (hLb : 0 ≤ Lb)
    (hS : SieveBound (sieveIdeals (span {72}) K) (sieveIdeals (span {72}) (2 * (N / absNorm g)))
      familyEntry Lb)
    {H : Finset (Ideal 𝓔)} (hH : H ⊆ sieveIdeals (span {72}) K) (y : Ideal 𝓔) :
    ∑ x ∈ H, ‖pairForm N g u z (fun b c =>
        (eulerPhi b * familyEntry (x * y) b) * (eulerPhi c * familyEntry (x * y) c))‖ ≤
      Lb * ∑ r ∈ idealsLe (2 * (N / absNorm g)),
        ∑ b ∈ (sieveShell (N / absNorm g)).filter (r ∣ ·), ‖reducedCoeff N g u z b‖ ^ 2 := by
  set P := N / absNorm g
  set w := reducedCoeff N g u z
  set S := sieveShell P
  set T := idealsLe (2 * P)
  have hSsq : ∀ b ∈ S, Squarefree b := fun b hb => (starred_of_mem_sieveShell hb).2.1.2
  have hT : ∀ b ∈ S, ∀ r, r ∣ b → r ∈ T := by
    intro b hb r hr
    have hb' := starred_of_mem_sieveShell hb
    rw [mem_idealsLe (by positivity)]
    exact le_trans (by exact_mod_cast absNorm_le_of_dvd hb'.2.1.1.1 hr) hb'.2.2.2
  set v : Ideal 𝓔 → ℂ := fun b => w b * (eulerPhi b * familyEntry y b)
  set v' : Ideal 𝓔 → ℂ := fun b => conj (w b) * (eulerPhi b * familyEntry y b)
  have hrow : ∀ x ∈ H, ‖pairForm N g u z (fun b c =>
        (eulerPhi b * familyEntry (x * y) b) * (eulerPhi c * familyEntry (x * y) c))‖ ≤
      ∑ r ∈ T, (‖∑ b ∈ S.filter (r ∣ ·), v b * familyEntry x b‖ ^ 2 +
        ‖∑ b ∈ S.filter (r ∣ ·), v' b * familyEntry x b‖ ^ 2) / 2 := by
    intro x _
    refine le_of_eq_of_le ?_ (norm_sum_coprime_le S T hSsq hT (fun b => v b * familyEntry x b)
      (fun c => v' c * familyEntry x c))
    congr 1
    unfold pairForm reducedPairs
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [v, v', familyEntry, map_mul]
    ring
  have hcol : ∀ r, ∀ f : Ideal 𝓔 → ℂ, (∀ b ∈ S, ‖f b‖ ≤ ‖w b‖) →
      ∑ x ∈ H, ‖∑ b ∈ S.filter (r ∣ ·), f b * familyEntry x b‖ ^ 2 ≤
        Lb * ∑ b ∈ S.filter (r ∣ ·), ‖w b‖ ^ 2 := by
    intro r f hf
    refine ((hS.restrict hH ((Finset.filter_subset _ _).trans (Finset.filter_subset _ _))) f).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb => ?_) hLb)
    exact pow_le_pow_left₀ (norm_nonneg _) (hf b (Finset.mem_filter.mp hb).1) 2
  have hvb : ∀ b ∈ S, ‖eulerPhi b * familyEntry y b‖ ≤ 1 := fun b hb => by
    rw [norm_mul]
    exact (mul_le_mul (norm_eulerPhi_le (hSsq b hb)) (norm_familyEntry_le _ _) (norm_nonneg _)
      zero_le_one).trans_eq (one_mul 1)
  have hv : ∀ b ∈ S, ‖v b‖ ≤ ‖w b‖ := fun b hb => by
    simp only [v, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa [norm_mul] using hvb b hb)
  have hv' : ∀ b ∈ S, ‖v' b‖ ≤ ‖w b‖ := fun b hb => by
    simp only [v', norm_mul, RCLike.norm_conj]
    exact mul_le_of_le_one_right (norm_nonneg _) (by simpa [norm_mul] using hvb b hb)
  calc _ ≤ ∑ x ∈ H, ∑ r ∈ T, (‖∑ b ∈ S.filter (r ∣ ·), v b * familyEntry x b‖ ^ 2 +
        ‖∑ b ∈ S.filter (r ∣ ·), v' b * familyEntry x b‖ ^ 2) / 2 := Finset.sum_le_sum hrow
    _ = ∑ r ∈ T, ((∑ x ∈ H, ‖∑ b ∈ S.filter (r ∣ ·), v b * familyEntry x b‖ ^ 2) +
        ∑ x ∈ H, ‖∑ b ∈ S.filter (r ∣ ·), v' b * familyEntry x b‖ ^ 2) / 2 := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun r _ => by rw [← Finset.sum_div, Finset.sum_add_distrib]
    _ ≤ ∑ r ∈ T, (Lb * ∑ b ∈ S.filter (r ∣ ·), ‖w b‖ ^ 2 +
        Lb * ∑ b ∈ S.filter (r ∣ ·), ‖w b‖ ^ 2) / 2 := by
      gcongr with r
      · exact hcol r v hv
      · exact hcol r v' hv'
    _ = _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun r _ => by ring

lemma norm_mu_le (e : Ideal 𝓔) : ‖mu e‖ ≤ 1 := by
  unfold mu
  exact norm_idealMoebius_le e

/-- The [main-term bound after (14)](../../../docs/gl-sieve/report.md#eq-14) over all row blocks. -/
theorem mainBound (quad : DeloupTuraevTheorem1) (W : 𝓢(ℝ, ℂ)) : MainBound W := by
  classical
  intro η hη
  obtain ⟨Cτ, hCτ, hτ⟩ := card_idealDivisors_le (show 0 < η / 4 by positivity)
  obtain ⟨Cr, hCr, hr⟩ := exists_sum_dvd_le (show 0 < η / 2 by positivity)
  set z0 := zeroMode (directWeight W)
  refine ⟨‖z0‖ * Cτ ^ 2 * Cr * 2 ^ (η / 2), by positivity,
    fun Lb hLb M N K δ hM hN hK hKM g u z hP => ?_⟩
  have hg0 : g ≠ ⊥ := by
    rintro rfl
    rw [absNorm_bot, Nat.cast_zero, div_zero] at hP
    linarith
  set P := N / absNorm g with hPdef
  have hgN : (1 : ℝ) ≤ absNorm g := by
    have : absNorm g ≠ 0 := by rwa [Ne, absNorm_eq_zero_iff]
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
  have hNg : (absNorm g : ℝ) ≤ N := by rwa [hPdef, le_div_iff₀ (by linarith), one_mul] at hP
  have hK0 : 0 < K := by linarith
  have hM0 : 0 < M := by linarith
  have hP0 : 0 ≤ P := by linarith
  obtain ⟨hLb0, hSB⟩ := hLb K (2 * P) hK (by linarith)
  set H : Ideal 𝓔 → Finset (Ideal 𝓔) := fun d => (sieveIdeals (span {72}) K).filter
    (fun x => IsCoprime x g ∧ K < (absNorm (x * d) : ℝ))
  set κ : Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → ℂ := fun e d x b c =>
    (eulerPhi b * familyEntry (x * (d * e)) b) * (eulerPhi c * familyEntry (x * (d * e)) c)
  set c₀ : ℂ := -(z0 * (√M : ℝ) * eulerPhi sixRad)
  have hform : ∑ i ∈ range (Nat.size ⌊K⌋₊), pairForm N g u z (fun b c =>
        (block W M N K δ g i).mainDual b c - (block W M N K δ g i).mainDirect b c) =
      c₀ * ∑ e ∈ idealDivisors g, ∑ d ∈ idealDivisors g, ∑ x ∈ H d,
        (mu e * invSqrtNorm (x * (d * e))) * pairForm N g u z (κ e d x) := by
    rw [← pairForm_sum, pairForm_congr (κ' := fun b c => c₀ * ∑ e ∈ idealDivisors g,
      ∑ d ∈ idealDivisors g, ∑ x ∈ H d, (mu e * invSqrtNorm (x * (d * e))) * κ e d x b c)]
    · rw [pairForm_const_mul, pairForm_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [pairForm_sum]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [pairForm_sum]
      exact Finset.sum_congr rfl fun x _ => pairForm_const_mul _ _
    · intro b c _ _ hbc hb hc
      obtain ⟨hpair, hg, hbg, hcg⟩ := isReducedPair_of_reducedCoeff hb hc hbc
      rw [sum_mainDiff_eq quad W N δ hM0 hK hpair hg hbg hcg]
      simp only [κ, H, c₀, mul_assoc]
      rfl
  have hν : ∀ e ∈ idealDivisors g, ∀ d ∈ idealDivisors g, ∀ x ∈ H d,
      ‖mu e * invSqrtNorm (x * (d * e))‖ ≤ (√K)⁻¹ := by
    intro e he d _ x hx
    have he0 : e ≠ ⊥ := ne_bot_of_mem_idealDivisors hg0 he
    have hxd : K < (absNorm (x * d) : ℝ) := (Finset.mem_filter.mp hx).2.2
    have he1 : (1 : ℝ) ≤ absNorm e := by
      have : absNorm e ≠ 0 := by rwa [Ne, absNorm_eq_zero_iff]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr this
    have hn : K ≤ (absNorm (x * (d * e)) : ℝ) := by
      rw [← mul_assoc, map_mul, Nat.cast_mul]
      nlinarith
    rw [norm_mul, invSqrtNorm_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_of_le_one_left (by positivity) (norm_mu_le e)).trans ?_
    exact inv_anti₀ (Real.sqrt_pos.mpr hK0) (Real.sqrt_le_sqrt hn)
  set R := ∑ r ∈ idealsLe (2 * P), ∑ b ∈ (sieveShell P).filter (r ∣ ·),
    ‖reducedCoeff N g u z b‖ ^ 2
  have hrow : ∀ e d, ∑ x ∈ H d, ‖pairForm N g u z (κ e d x)‖ ≤ Lb K (2 * P) * R := fun e d =>
    sum_norm_pairForm_le hP0 hLb0 hSB (Finset.filter_subset _ _) (d * e)
  have hR : R ≤ Cr * (2 * P + 1) ^ (η / 2) * localNormSq N g u z :=
    (hr P hP0 (fun b => ‖reducedCoeff N g u z b‖ ^ 2) fun _ => by positivity).trans
      (mul_le_mul_of_nonneg_left (sum_reducedCoeff_sq_le N g u z) (by positivity))
  set τ : ℝ := ((idealDivisors g).card : ℝ)
  have hc₀ : ‖c₀‖ ≤ ‖z0‖ * √M := by
    rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_right (by positivity) (norm_eulerPhi_le sixRad_squarefree)
  have hmain : ‖∑ i ∈ range (Nat.size ⌊K⌋₊), pairForm N g u z (fun b c =>
        (block W M N K δ g i).mainDual b c - (block W M N K δ g i).mainDirect b c)‖ ≤
      ‖z0‖ * √M * ((√K)⁻¹ * (τ * τ * (Lb K (2 * P) * R))) := by
    rw [hform, norm_mul]
    refine mul_le_mul hc₀ ?_ (norm_nonneg _) (by positivity)
    calc _ ≤ ∑ e ∈ idealDivisors g, ∑ d ∈ idealDivisors g, ∑ x ∈ H d,
          ‖mu e * invSqrtNorm (x * (d * e)) * pairForm N g u z (κ e d x)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun e _ => (norm_sum_le _ _).trans
            (Finset.sum_le_sum fun d _ => norm_sum_le _ _))
      _ ≤ ∑ e ∈ idealDivisors g, ∑ d ∈ idealDivisors g,
          (√K)⁻¹ * ∑ x ∈ H d, ‖pairForm N g u z (κ e d x)‖ := by
          refine Finset.sum_le_sum fun e he => Finset.sum_le_sum fun d hd => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun x hx => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_right (hν e he d hd x hx) (norm_nonneg _)
      _ ≤ ∑ e ∈ idealDivisors g, ∑ d ∈ idealDivisors g, (√K)⁻¹ * (Lb K (2 * P) * R) :=
          Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun d _ =>
            mul_le_mul_of_nonneg_left (hrow e d) (by positivity)
      _ = (√K)⁻¹ * (τ * τ * (Lb K (2 * P) * R)) := by
          simp only [Finset.sum_const, nsmul_eq_mul, τ]
          ring
  -- the losses
  set Q := 2 * M * N
  have hQ1 : 1 ≤ Q := by nlinarith
  have hτ' : τ ≤ Cτ * Q ^ (η / 4) :=
    (hτ g hg0).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Nat.cast_nonneg _) (by nlinarith) (by positivity)) hCτ)
  have hPQ : (2 * P + 1) ^ (η / 2) ≤ 2 ^ (η / 2) * Q ^ (η / 2) := by
    rw [← Real.mul_rpow (by norm_num) (by positivity)]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    have : P ≤ N := div_le_self (by linarith) hgN
    nlinarith
  have hQ : Q ^ (η / 4) * Q ^ (η / 4) * Q ^ (η / 2) = Q ^ η := by
    rw [← Real.rpow_add (by positivity), ← Real.rpow_add (by positivity)]
    ring_nf
  have hsq : √M * (√K)⁻¹ = √(M / K) := by
    rw [Real.sqrt_div' _ hK0.le, div_eq_mul_inv]
  have hZ := localNormSq_nonneg N g u z
  have hτ0 : 0 ≤ τ := Nat.cast_nonneg _
  refine hmain.trans ?_
  calc ‖z0‖ * √M * ((√K)⁻¹ * (τ * τ * (Lb K (2 * P) * R)))
      ≤ ‖z0‖ * √M * ((√K)⁻¹ * ((Cτ * Q ^ (η / 4)) * (Cτ * Q ^ (η / 4)) *
          (Lb K (2 * P) * (Cr * (2 ^ (η / 2) * Q ^ (η / 2)) * localNormSq N g u z)))) := by
        gcongr
        exact hR.trans (by gcongr)
    _ = ‖z0‖ * Cτ ^ 2 * Cr * 2 ^ (η / 2) * (Q ^ (η / 4) * Q ^ (η / 4) * Q ^ (η / 2)) *
          localNormSq N g u z * (√M * (√K)⁻¹) * Lb K (2 * P) := by ring
    _ = _ := by rw [hQ, hsq]

/-- The fixed-gcd estimate [§5, (15)](../../../docs/gl-sieve/report.md#eq-15) for a sieve weight. `SieveEdgeCases` settles the two
edge cases and `mainBound` the main terms. -/
theorem localGcdEstimate_of_main (quad : DeloupTuraevTheorem1) {α : ℝ} (hα : 1 ≤ α)
    (hE : ShellExponent α) {W : 𝓢(ℝ, ℂ)} (hW : IsSieveWeight W) (hsub : ExplicitFormula W)
    (herr : ErrorBound α W) : LocalGcdEstimate α W :=
  localGcdEstimate_of_pieces quad hα hE hsub herr (mainBound quad W)
    (norm_localSum_le_of_lt_one hW) fun _ hη => norm_localSum_le_of_K_lt_one hW hη

end Masullo.QRH.MeanSquare
