import Masullo.QRH.MeanSquare.General.DivisorSeparation

/-! # Cancellation of the two half-moments at fixed gcd, equation [(14)](../../../../docs/gl-sieve/report.md#eq-14 "Report, §5") -/

noncomputable section

open NumberField Ideal Finset UniqueFactorizationMonoid

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓞ₖ" => 𝓞 k
local notation "𝓘" => Ideal 𝓞ₖ

variable {s : Ideal (𝓞 k)}

/-- `d ↦ N(d)^{-1/2}`. -/
def invSqrtNorm : 𝓘 →* ℂ where
  toFun d := ((√(absNorm d : ℝ))⁻¹ : ℝ)
  map_one' := by simp
  map_mul' x y := by
    simp only [map_mul, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), mul_inv,
      Complex.ofReal_mul]

/-- `d ↦ N(d)^{-1}`. -/
def invNorm : 𝓘 →* ℂ where
  toFun d := ((absNorm d : ℝ)⁻¹ : ℝ)
  map_one' := by simp
  map_mul' x y := by simp only [map_mul, Nat.cast_mul, mul_inv, Complex.ofReal_mul]

lemma invSqrtNorm_apply (d : 𝓘) : invSqrtNorm d = ((√(absNorm d : ℝ))⁻¹ : ℝ) := rfl

lemma invNorm_apply (d : 𝓘) : invNorm d = ((absNorm d : ℝ)⁻¹ : ℝ) := rfl

lemma invSqrtNorm_sq (d : 𝓘) : invSqrtNorm d ^ 2 = invNorm d := by
  rw [invSqrtNorm_apply, invNorm_apply, ← Complex.ofReal_pow, inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg _)]

/-- `ψ(d) = χ(d) N(d)^{-1/2}`. -/
def halfChar (χ : 𝓘 →*₀ ℂ) : 𝓘 →* ℂ := χ.toMonoidHom * invSqrtNorm

lemma halfChar_apply (χ : 𝓘 →*₀ ℂ) (d : 𝓘) : halfChar χ d = χ d * invSqrtNorm d :=
  rfl

/-- `Φ(x) = Σ_{d ∣ x} μ(d)/N(d)`, which is `∏_{p ∣ x} (1 - 1/N p)` for squarefree `x`. -/
def eulerPhi (x : 𝓘) : ℂ := ∑ d ∈ idealDivisors x, mu d * invNorm d

open Classical in
/-- `a = h d` with `d = a + g ∣ g` and `(h, g) = 1`, for starred rows and a starred `g`. -/
theorem sum_sieveIdeals_split {g : 𝓘} (hgs : Squarefree g) (hgc : IsCoprime g s) (K : ℝ) (hK : 0 ≤ K) (f : 𝓘 → ℂ) :
    ∑ a ∈ sieveIdeals s K, f a =
      ∑ d ∈ idealDivisors g, ∑ h ∈ (sieveIdeals s K).filter
        (fun h => IsCoprime h g ∧ (absNorm (h * d) : ℝ) ≤ K), f (h * d) := by
  have hg0 : g ≠ ⊥ := hgs.ne_zero
  have hmaps : ∀ a ∈ sieveIdeals s K, a ⊔ g ∈ idealDivisors g := fun a _ =>
    (mem_idealDivisors hg0).mpr (Ideal.dvd_iff_le.mpr le_sup_right)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdg : d ∣ g := (mem_idealDivisors hg0).mp hd
  have hdS := hgs.squarefree_of_dvd hdg
  have hd0 := hdS.ne_zero
  symm
  refine Finset.sum_bij (fun h _ => h * d) ?_ ?_ ?_ fun _ _ => rfl
  · intro h hh
    obtain ⟨hhA, hcop, hN⟩ := Finset.mem_filter.mp hh
    obtain ⟨-, hsq, hc72⟩ := (mem_cutoff hK).mp hhA
    have hcd : IsCoprime h d := hcop.of_isCoprime_of_dvd_right hdg
    rw [Finset.mem_filter]
    refine ⟨(mem_cutoff hK).mpr ⟨hN, squarefree_mul_iff.mpr ⟨hcd.isRelPrime, hsq, hdS⟩, ?_⟩, ?_⟩
    · exact hc72.mul_left (hgc.of_isCoprime_of_dvd_left hdg)
    · apply le_antisymm
      · exact sup_le Ideal.mul_le_right (Ideal.dvd_iff_le.mp hdg)
      · calc d = d * (h ⊔ g) := by rw [isCoprime_iff_sup_eq.mp hcop, mul_top]
          _ = d * h ⊔ d * g := Ideal.mul_sup _ _ _
          _ ≤ h * d ⊔ g := sup_le_sup (by rw [mul_comm]) Ideal.mul_le_right
  · intro h₁ _ h₂ _ h
    exact mul_right_cancel₀ hd0 h
  · intro a ha
    obtain ⟨haA, hag⟩ := Finset.mem_filter.mp ha
    obtain ⟨haN, has, ha72⟩ := (mem_cutoff hK).mp haA
    have hda : d ∣ a := Ideal.dvd_iff_le.mpr (hag ▸ le_sup_left)
    obtain ⟨h, rfl⟩ := hda
    have hhd : h ∣ d * h := dvd_mul_left h d
    have hcop : IsCoprime h g := by
      by_contra hn
      have hne : h ⊔ g ≠ ⊤ := fun e => hn (isCoprime_iff_sup_eq.mpr e)
      obtain ⟨P, hPm, hP⟩ := Ideal.exists_le_maximal _ hne
      have hhP : h ≤ P := le_sup_left.trans hP
      have hgP : g ≤ P := le_sup_right.trans hP
      have hdP : d ≤ P := by
        rw [← hag]
        exact sup_le (Ideal.mul_le_right.trans hhP) hgP
      have hPP : P * P ∣ d * h := mul_dvd_mul (Ideal.dvd_iff_le.mpr hdP) (Ideal.dvd_iff_le.mpr hhP)
      exact hPm.ne_top (Ideal.isUnit_iff.mp (has _ hPP))
    refine ⟨h, Finset.mem_filter.mpr ⟨(mem_cutoff hK).mpr ⟨?_, has.squarefree_of_dvd hhd,
      ha72.of_isCoprime_of_dvd_left hhd⟩, hcop, by rwa [mul_comm]⟩, mul_comm _ _⟩
    refine le_trans ?_ haN
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr has.ne_zero)) (map_dvd absNorm hhd)

/-- `Σ_{d ∣ xy} μ(d) φ(d)` splits over a coprime squarefree product. -/
lemma sum_mu_mul_coprime {x y : 𝓘} (hx : Squarefree x) (hy : Squarefree y)
    (h : IsCoprime x y) (φ : 𝓘 →* ℂ) :
    ∑ d ∈ idealDivisors (x * y), mu d * φ d =
      (∑ d ∈ idealDivisors x, mu d * φ d) * ∑ d ∈ idealDivisors y, mu d * φ d := by
  rw [sum_idealDivisors_mu_eq_prod (squarefree_mul_iff.mpr ⟨h.isRelPrime, hx, hy⟩),
    sum_idealDivisors_mu_eq_prod hx, sum_idealDivisors_mu_eq_prod hy,
    prod_normalizedFactors_mul hx.ne_zero hy.ne_zero h]

lemma eulerPhi_mul {x y : 𝓘} (hx : Squarefree x) (hy : Squarefree y) (h : IsCoprime x y) :
    eulerPhi (x * y) = eulerPhi x * eulerPhi y :=
  sum_mu_mul_coprime hx hy h invNorm

/-- `(1 - ψ p)(1 + ψ p) = 1 - 1/N p` when `χ(p)² = 1` at every prime `p ∣ j`. -/
lemma sum_mu_halfChar_mul_sum {j : 𝓘} (hj : Squarefree j) (χ : 𝓘 →*₀ ℂ)
    (hχ : ∀ p ∈ (normalizedFactors j).toFinset, χ p ^ 2 = 1) :
    (∑ e ∈ idealDivisors j, mu e * halfChar χ e) * (∑ a ∈ idealDivisors j, halfChar χ a) =
      eulerPhi j := by
  rw [eulerPhi, sum_idealDivisors_mu_eq_prod hj, sum_idealDivisors_eq_prod hj,
    sum_idealDivisors_mu_eq_prod hj, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have h2 : halfChar χ p ^ 2 = invNorm p := by
    rw [halfChar_apply, mul_pow, hχ p hp, one_mul, invSqrtNorm_sq]
  linear_combination -h2

lemma norm_eulerPhi_le {x : 𝓘} (hx : Squarefree x) : ‖eulerPhi x‖ ≤ 1 := by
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

open Classical in
/-- In [(14)](../../../../docs/gl-sieve/report.md#eq-14 "Report, §5"), splitting `a = h d` expresses the bracket as minus the rows with `N h ≤ K < N(h d)`. -/
theorem bracket_eq {g : 𝓘} (hgs : Squarefree g) (hgc : IsCoprime g s) (K : ℝ) (hK : 0 ≤ K) (χ : 𝓘 →*₀ ℂ)
    (hχ : ∀ p ∈ (normalizedFactors g).toFinset, χ p ^ 2 = 1) :
    (∑ e ∈ idealDivisors g, mu e * halfChar χ e) *
        (∑ a ∈ sieveIdeals s K, halfChar χ a) -
      eulerPhi g * ∑ a ∈ (sieveIdeals s K).filter (IsCoprime · g), halfChar χ a =
    -((∑ e ∈ idealDivisors g, mu e * halfChar χ e) *
      ∑ d ∈ idealDivisors g, halfChar χ d * ∑ h ∈ (sieveIdeals s K).filter
        (fun h => IsCoprime h g ∧ K < (absNorm (h * d) : ℝ)), halfChar χ h) := by
  have hsplit : ∀ d, ∑ a ∈ (sieveIdeals s K).filter (IsCoprime · g), halfChar χ a =
      ∑ h ∈ (sieveIdeals s K).filter
          (fun h => IsCoprime h g ∧ (absNorm (h * d) : ℝ) ≤ K), halfChar χ h +
        ∑ h ∈ (sieveIdeals s K).filter
          (fun h => IsCoprime h g ∧ K < (absNorm (h * d) : ℝ)), halfChar χ h := by
    intro d
    rw [← Finset.sum_filter_add_sum_filter_not ((sieveIdeals s K).filter (IsCoprime · g))
      (fun h => (absNorm (h * d) : ℝ) ≤ K), Finset.filter_filter, Finset.filter_filter]
    simp only [not_le]
  have hd : ∀ d ∈ idealDivisors g,
      ∑ h ∈ (sieveIdeals s K).filter
          (fun h => IsCoprime h g ∧ (absNorm (h * d) : ℝ) ≤ K), halfChar χ (h * d) -
        halfChar χ d * ∑ a ∈ (sieveIdeals s K).filter (IsCoprime · g), halfChar χ a =
      -(halfChar χ d * ∑ h ∈ (sieveIdeals s K).filter
          (fun h => IsCoprime h g ∧ K < (absNorm (h * d) : ℝ)), halfChar χ h) := by
    intro d _
    rw [hsplit d]
    simp only [map_mul, ← Finset.sum_mul]
    ring
  have key : ∑ d ∈ idealDivisors g, ∑ h ∈ (sieveIdeals s K).filter
        (fun h => IsCoprime h g ∧ (absNorm (h * d) : ℝ) ≤ K), halfChar χ (h * d) -
      (∑ a ∈ idealDivisors g, halfChar χ a) *
        ∑ a ∈ (sieveIdeals s K).filter (IsCoprime · g), halfChar χ a =
      -∑ d ∈ idealDivisors g, halfChar χ d * ∑ h ∈ (sieveIdeals s K).filter
        (fun h => IsCoprime h g ∧ K < (absNorm (h * d) : ℝ)), halfChar χ h := by
    rw [Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hd
  rw [← sum_mu_halfChar_mul_sum hgs χ hχ, sum_sieveIdeals_split hgs hgc K hK]
  linear_combination (∑ e ∈ idealDivisors g, mu e * halfChar χ e) * key


end Masullo.QRH.MeanSquare.General
