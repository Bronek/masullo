import Masullo.QRH.MeanSquare.SieveBlocks
import Masullo.QRH.MeanSquare.DualTail

/-!
# Divisor sums, coprime pairs and reduced coefficients

The error estimate in [§4, (12a)](../../../docs/gl-sieve/report.md#eq-12a) and the main-term identity in [§5, (14)](../../../docs/gl-sieve/report.md#eq-14) use the following divisor calculations.

* divisor sums of a multiplicative function over a squarefree ideal as Euler products
  (`sum_idealDivisors_eq_prod`, `sum_idealDivisors_mu_eq_prod`), and the splitting of the
  Euler product over a coprime product (`prod_normalizedFactors_mul`);
* the Möbius detection of coprimality over any finite set of candidate divisors
  (`sum_mu_dvd_dvd`), and the resulting bound for a bilinear sum over coprime pairs
  (`norm_sum_coprime_le`): the `d' = 1` case of the divisor separation in [§4, (12a)](../../../docs/gl-sieve/report.md#eq-12a);
* the support of the reduced coefficients (`reducedCoeff_ne_zero`,
  `isReducedPair_of_reducedCoeff`) and their energy (`sum_reducedCoeff_sq_le`);
* the row blocks partition the starred rows of norm at most `K` (`sum_range_rows`);
* the splitting `a = h d` with `d = a + g` of a starred row (`sum_sieveIdeals_split`).
-/

noncomputable section

open NumberField Ideal Finset UniqueFactorizationMonoid
open scoped ComplexConjugate

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

/-! ### Euler products of divisor sums -/

private lemma prime_of_mem_factors' {g P : Ideal 𝓔} (hP : P ∈ (normalizedFactors g).toFinset) :
    Prime P :=
  prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)

private lemma normalizedFactors_prod_subset' {g : Ideal 𝓔} {s : Finset (Ideal 𝓔)}
    (hs : s ⊆ (normalizedFactors g).toFinset) : normalizedFactors (∏ P ∈ s, P) = s.val := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
  exact normalizedFactors_prod_of_prime fun P hP => prime_of_mem_factors' (hs hP)

private lemma mu_prod_subset {g : Ideal 𝓔} {s : Finset (Ideal 𝓔)}
    (hs : s ⊆ (normalizedFactors g).toFinset) : mu (∏ P ∈ s, P) = (-1) ^ s.card := by
  have h0 : ∏ P ∈ s, P ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun P hP => (prime_of_mem_factors' (hs hP)).ne_zero
  have hsq : Squarefree (∏ P ∈ s, P) := by
    rw [squarefree_iff_nodup_normalizedFactors h0, normalizedFactors_prod_subset' hs]
    exact s.nodup
  simp only [mu, Masullo.QRH.idealMoebius, hsq, ↓reduceIte, normalizedFactors_prod_subset' hs,
    Finset.card_val]
  push_cast
  rfl

private lemma sum_idealDivisors_eq_sum_powerset {j : Ideal 𝓔} (hj : Squarefree j)
    (f : Ideal 𝓔 → ℂ) :
    ∑ d ∈ idealDivisors j, f d =
      ∑ s ∈ (normalizedFactors j).toFinset.powerset, f (∏ P ∈ s, P) := by
  rw [← finsum_dvd_eq_sum_idealDivisors hj.ne_zero, finsum_dvd_eq_sum hj]

/-- `Σ_{d ∣ j} φ(d) = ∏_{p ∣ j} (1 + φ(p))` for squarefree `j`. -/
theorem sum_idealDivisors_eq_prod {j : Ideal 𝓔} (hj : Squarefree j) (φ : Ideal 𝓔 →* ℂ) :
    ∑ d ∈ idealDivisors j, φ d = ∏ p ∈ (normalizedFactors j).toFinset, (1 + φ p) := by
  rw [sum_idealDivisors_eq_sum_powerset hj, Finset.prod_one_add]
  exact Finset.sum_congr rfl fun s _ => map_prod φ _ _

/-- `Σ_{d ∣ j} μ(d) φ(d) = ∏_{p ∣ j} (1 - φ(p))` for squarefree `j`. -/
theorem sum_idealDivisors_mu_eq_prod {j : Ideal 𝓔} (hj : Squarefree j) (φ : Ideal 𝓔 →* ℂ) :
    ∑ d ∈ idealDivisors j, mu d * φ d = ∏ p ∈ (normalizedFactors j).toFinset, (1 - φ p) := by
  simp only [sub_eq_add_neg]
  rw [sum_idealDivisors_eq_sum_powerset hj (fun d => mu d * φ d), Finset.prod_one_add]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs := Finset.mem_powerset.mp hs
  rw [mu_prod_subset hs, map_prod, Finset.prod_neg]

/-- The prime factors of a coprime product are the disjoint union of those of the factors. -/
theorem prod_normalizedFactors_mul {x y : Ideal 𝓔} (hx : x ≠ ⊥) (hy : y ≠ ⊥) (h : IsCoprime x y)
    (f : Ideal 𝓔 → ℂ) :
    ∏ p ∈ (normalizedFactors (x * y)).toFinset, f p =
      (∏ p ∈ (normalizedFactors x).toFinset, f p) * ∏ p ∈ (normalizedFactors y).toFinset, f p := by
  classical
  rw [normalizedFactors_mul hx hy, Multiset.toFinset_add, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p hpx hpy
  rw [Multiset.mem_toFinset] at hpx hpy
  have hp : Prime p := prime_of_normalized_factor p hpx
  exact hp.not_isUnit (h.isUnit_of_dvd' (dvd_of_mem_normalizedFactors hpx)
    (dvd_of_mem_normalizedFactors hpy))

/-! ### Coprime pairs -/

open Classical in
/-- Möbius detection of `(b, c) = 1` over any finite set containing the divisors of `c`. -/
theorem sum_mu_dvd_dvd {b c : Ideal 𝓔} (hc : Squarefree c) {T : Finset (Ideal 𝓔)}
    (hT : ∀ r, r ∣ c → r ∈ T) :
    ∑ r ∈ T, (if r ∣ b ∧ r ∣ c then mu r else 0) = if IsCoprime b c then 1 else 0 := by
  have hc0 : c ≠ ⊥ := hc.ne_zero
  have hsub : idealDivisors c ⊆ T := fun r hr => hT r ((mem_idealDivisors hc0).mp hr)
  rw [← Finset.sum_subset hsub, ← sum_idealDivisors_moebius hc0 hc b]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have := (mem_idealDivisors hc0).mp hr
    simp [this, mu]
  · intro r _ hr
    have : ¬ r ∣ c := fun h => hr ((mem_idealDivisors hc0).mpr h)
    simp [this]

open Classical in
/-- A bilinear sum over coprime pairs of squarefree ideals, by Möbius over the common
divisors `r` and `|xy| ≤ (|x|² + |y|²)/2`. -/
theorem norm_sum_coprime_le (S T : Finset (Ideal 𝓔)) (hS : ∀ b ∈ S, Squarefree b)
    (hT : ∀ b ∈ S, ∀ r, r ∣ b → r ∈ T) (x y : Ideal 𝓔 → ℂ) :
    ‖∑ p ∈ (S ×ˢ S).filter (fun p => IsCoprime p.1 p.2), x p.1 * y p.2‖ ≤
      ∑ r ∈ T, (‖∑ b ∈ S.filter (r ∣ ·), x b‖ ^ 2 + ‖∑ c ∈ S.filter (r ∣ ·), y c‖ ^ 2) / 2 := by
  have key : ∑ p ∈ (S ×ˢ S).filter (fun p => IsCoprime p.1 p.2), x p.1 * y p.2 =
      ∑ r ∈ T, mu r * ((∑ b ∈ S.filter (r ∣ ·), x b) * ∑ c ∈ S.filter (r ∣ ·), y c) := by
    have h1 : ∀ p ∈ S ×ˢ S, (if IsCoprime p.1 p.2 then x p.1 * y p.2 else 0) =
        ∑ r ∈ T, (if r ∣ p.1 ∧ r ∣ p.2 then mu r * (x p.1 * y p.2) else 0) := by
      intro p hp
      rw [Finset.mem_product] at hp
      have := sum_mu_dvd_dvd (hS p.2 hp.2) (T := T) (hT p.2 hp.2) (b := p.1)
      calc _ = (if IsCoprime p.1 p.2 then (1 : ℂ) else 0) * (x p.1 * y p.2) := by
            split_ifs <;> simp
        _ = _ := by
            rw [← this, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => ?_
            split_ifs <;> simp
    rw [Finset.sum_filter, Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum, Finset.sum_product]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp_all
  rw [key]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
  rw [norm_mul, norm_mul]
  have hμ : ‖mu r‖ ≤ 1 := norm_idealMoebius_le r
  have hpq := two_mul_le_add_sq ‖∑ b ∈ S.filter (r ∣ ·), x b‖ ‖∑ c ∈ S.filter (r ∣ ·), y c‖
  have h0 : 0 ≤ ‖∑ b ∈ S.filter (r ∣ ·), x b‖ * ‖∑ c ∈ S.filter (r ∣ ·), y c‖ :=
    mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

open Classical in
/-- The divisor multiplicities cost `(2X)^η`: `Σ_r Σ_{b ∈ (X, 2X], r ∣ b} f(b) ≪ X^η Σ_b f(b)`. -/
theorem exists_sum_dvd_le {η : ℝ} (hη : 0 < η) : ∃ C ≥ (0 : ℝ), ∀ X : ℝ, 0 ≤ X →
    ∀ f : Ideal 𝓔 → ℝ, (∀ b, 0 ≤ f b) →
      ∑ r ∈ idealsLe (2 * X), ∑ b ∈ (sieveShell X).filter (r ∣ ·), f b ≤
        C * (2 * X + 1) ^ η * ∑ b ∈ sieveShell X, f b := by
  obtain ⟨C, hC, hτ⟩ := card_idealDivisors_le hη
  refine ⟨C, hC, fun X hX f hf => ?_⟩
  have hswap : ∑ r ∈ idealsLe (2 * X), ∑ b ∈ (sieveShell X).filter (r ∣ ·), f b =
      ∑ b ∈ sieveShell X, ((idealsLe (2 * X)).filter (· ∣ b)).card * f b := by
    simp only [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hswap, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  obtain ⟨-, hle, hsq, -⟩ := (mem_sieveShell hX).mp hb
  have hb0 : b ≠ ⊥ := hsq.ne_zero
  have hcard : (((idealsLe (2 * X)).filter (· ∣ b)).card : ℝ) ≤ C * (2 * X + 1) ^ η := by
    calc _ ≤ ((idealDivisors b).card : ℝ) := by
          refine Nat.cast_le.mpr (Finset.card_le_card fun r hr => ?_)
          exact (mem_idealDivisors hb0).mpr (Finset.mem_filter.mp hr).2
      _ ≤ C * (absNorm b : ℝ) ^ η := hτ b hb0
      _ ≤ _ := by
          gcongr
          linarith
  calc _ ≤ C * (2 * X + 1) ^ η * f b := mul_le_mul_of_nonneg_right hcard (hf b)
    _ = _ := by ring

/-! ### Reduced coefficients -/

lemma away_of_dvd {a n : Ideal 𝓔} (hn : AwayFromSix n) (h : a ∣ n) : AwayFromSix a :=
  ⟨ne_zero_of_dvd_ne_zero hn.1 h, hn.2.of_isCoprime_of_dvd_left h⟩

lemma starred_of_dvd {a n : Ideal 𝓔} (hn : Starred n) (h : a ∣ n) : Starred a :=
  ⟨away_of_dvd hn.1 h, hn.2.squarefree_of_dvd h⟩

private lemma pos_absNorm {a : Ideal 𝓔} (h : a ≠ ⊥) : 0 < absNorm a :=
  Nat.pos_of_ne_zero (by rw [Ne, absNorm_eq_zero_iff]; exact h)

lemma starred_of_mem_sieveShell {N : ℝ} {b : Ideal 𝓔} (hb : b ∈ sieveShell N) :
    0 < N ∧ Starred b ∧ N < (absNorm b : ℝ) ∧ (absNorm b : ℝ) ≤ 2 * N := by
  classical
  simp only [sieveShell, Finset.mem_filter] at hb
  obtain ⟨hmem, hlt⟩ := hb
  simp only [sieveIdeals, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hmem
  obtain ⟨hle, hsq, hc⟩ := hmem
  have hN : 0 < N := by
    have h1 : 0 < ⌊2 * N⌋₊ := lt_of_lt_of_le (pos_absNorm hsq.ne_zero) hle
    have := Nat.floor_pos.mp h1
    linarith
  refine ⟨hN, ⟨⟨hsq.ne_zero, hc.of_isCoprime_of_dvd_right
    (span_singleton_dvd_span_singleton_iff_dvd.mpr ⟨12, by norm_num⟩)⟩, hsq⟩, hlt, ?_⟩
  exact (Nat.le_floor_iff (by linarith)).mp hle

section reduced

variable {N : ℝ} {g : Ideal 𝓔} {u : QuadraticFamilyClass} {z : Ideal 𝓔 → ℂ}

theorem reducedCoeff_ne_zero {b : Ideal 𝓔} (h : reducedCoeff N g u z b ≠ 0) :
    IsCoprime b g ∧ g * b ∈ sieveShell N ∧ familyClass (g * b) = u := by
  unfold reducedCoeff at h
  split_ifs at h with hc
  · exact hc
  · exact absurd rfl h

/-- On the support, two coprime reduced columns form a reduced pair, and `g` is starred and
prime to both. -/
theorem isReducedPair_of_reducedCoeff {b c : Ideal 𝓔} (hb : reducedCoeff N g u z b ≠ 0)
    (hc : reducedCoeff N g u z c ≠ 0) (hbc : IsCoprime b c) :
    IsReducedPair b c ∧ Starred g ∧ IsCoprime b g ∧ IsCoprime c g := by
  obtain ⟨hbg, hbs, hbu⟩ := reducedCoeff_ne_zero hb
  obtain ⟨hcg, hcs, hcu⟩ := reducedCoeff_ne_zero hc
  have hb' := (starred_of_mem_sieveShell hbs).2.1
  have hc' := (starred_of_mem_sieveShell hcs).2.1
  have hSb' : Starred b := starred_of_dvd hb' (dvd_mul_left b g)
  have hSc' : Starred c := starred_of_dvd hc' (dvd_mul_left c g)
  have hSg : Starred g := starred_of_dvd hb' (dvd_mul_right g b)
  refine ⟨⟨hSb', hSc', hbc, ?_⟩, hSg, hbg, hcg⟩
  rw [familyClass_mul hSg.1 hSb'.1] at hbu
  rw [familyClass_mul hSg.1 hSc'.1] at hcu
  exact mul_left_cancel (hbu.trans hcu.symm)

/-- A reduced column in the support lies in the reduced shell `(P, 2P]`. -/
theorem mem_sieveShell_of_reducedCoeff {b : Ideal 𝓔} (hb : reducedCoeff N g u z b ≠ 0) :
    b ∈ sieveShell (N / absNorm g) := by
  obtain ⟨-, hbs, -⟩ := reducedCoeff_ne_zero hb
  obtain ⟨hN, hst, hlt, hle⟩ := starred_of_mem_sieveShell hbs
  have hb' : Starred b := starred_of_dvd hst (dvd_mul_left b g)
  have hg' : Starred g := starred_of_dvd hst (dvd_mul_right g b)
  have hgpos : (0 : ℝ) < absNorm g := Nat.cast_pos.mpr (pos_absNorm hg'.1.1)
  rw [map_mul, Nat.cast_mul] at hlt hle
  have hP : 0 ≤ N / absNorm g := by positivity
  rw [mem_sieveShell hP]
  refine ⟨?_, ?_, hb'.2, ?_⟩
  · rw [div_lt_iff₀ hgpos]; linarith
  · rw [← mul_div_assoc, le_div_iff₀ hgpos]; linarith
  · obtain ⟨-, -, -, hc72⟩ := (mem_sieveShell hN.le).mp hbs
    exact hc72.of_isCoprime_of_dvd_left (dvd_mul_left b g)

/-- The reduced energy is at most `Z_{g,u}²`. -/
theorem sum_reducedCoeff_sq_le (N : ℝ) (g : Ideal 𝓔) (u : QuadraticFamilyClass)
    (z : Ideal 𝓔 → ℂ) :
    ∑ b ∈ sieveShell (N / absNorm g), ‖reducedCoeff N g u z b‖ ^ 2 ≤ localNormSq N g u z := by
  classical
  set F := (sieveShell (N / absNorm g)).filter fun b => reducedCoeff N g u z b ≠ 0 with hF
  have h1 : ∑ b ∈ sieveShell (N / absNorm g), ‖reducedCoeff N g u z b‖ ^ 2 =
      ∑ b ∈ F, ‖reducedCoeff N g u z b‖ ^ 2 := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun b _ hb => ?_).symm
    have : reducedCoeff N g u z b = 0 := by
      by_contra h
      exact hb (Finset.mem_filter.mpr ⟨‹_›, h⟩)
    simp [this]
  have hg0 : ∀ b ∈ F, g ≠ ⊥ := fun b hb => by
    have hb' := (Finset.mem_filter.mp hb).2
    obtain ⟨-, hbs, -⟩ := reducedCoeff_ne_zero hb'
    exact (starred_of_dvd (starred_of_mem_sieveShell hbs).2.1 (dvd_mul_right g b)).1.1
  have hinj : Set.InjOn (fun b => g * b) F := fun b hb c _ h =>
    mul_left_cancel₀ (hg0 b hb) h
  have h2 : ∑ b ∈ F, ‖reducedCoeff N g u z b‖ ^ 2 = ∑ y ∈ F.image (fun b => g * b), ‖z y‖ ^ 2 := by
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hb' := (Finset.mem_filter.mp hb).2
    simp only [reducedCoeff, ite_eq_left_iff.mpr fun h => absurd (reducedCoeff_ne_zero hb') h]
  rw [h1, h2]
  unfold localNormSq
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
  intro y hy
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨hcop, hbs, hu⟩ := reducedCoeff_ne_zero (Finset.mem_filter.mp hb).2
  exact Finset.mem_filter.mpr ⟨hbs, dvd_mul_right g b, hu⟩

/-- `pairForm` sees its kernel only on supported coprime pairs of the reduced shell. -/
theorem pairForm_congr {κ κ' : Ideal 𝓔 → Ideal 𝓔 → ℂ}
    (h : ∀ b c, b ∈ sieveShell (N / absNorm g) → c ∈ sieveShell (N / absNorm g) →
      IsCoprime b c → reducedCoeff N g u z b ≠ 0 → reducedCoeff N g u z c ≠ 0 → κ b c = κ' b c) :
    pairForm N g u z κ = pairForm N g u z κ' := by
  unfold pairForm
  refine Finset.sum_congr rfl fun p hp => ?_
  simp only [reducedPairs, Finset.mem_filter, Finset.mem_product] at hp
  by_cases h1 : reducedCoeff N g u z p.1 = 0
  · simp [h1]
  by_cases h2 : reducedCoeff N g u z p.2 = 0
  · simp [h2]
  rw [h _ _ hp.1.1 hp.1.2 hp.2 h1 h2]

theorem pairForm_sum {ι : Type*} (s : Finset ι) (κ : ι → Ideal 𝓔 → Ideal 𝓔 → ℂ) :
    pairForm N g u z (fun b c => ∑ i ∈ s, κ i b c) = ∑ i ∈ s, pairForm N g u z (κ i) := by
  simp only [pairForm, Finset.mul_sum]
  exact Finset.sum_comm

theorem pairForm_const_mul (t : ℂ) (κ : Ideal 𝓔 → Ideal 𝓔 → ℂ) :
    pairForm N g u z (fun b c => t * κ b c) = t * pairForm N g u z κ := by
  simp only [pairForm, Finset.mul_sum]
  exact Finset.sum_congr rfl fun p _ => by ring

end reduced

/-! ### Rows -/

lemma mem_sieveIdeals' {c : Ideal 𝓔} {X : ℝ} {a : Ideal 𝓔} :
    a ∈ sieveIdeals c X ↔ (absNorm a : ℝ) ≤ X ∧ Squarefree a ∧ IsCoprime a c := by
  by_cases hX : 0 ≤ X
  · exact mem_sieveIdeals hX
  · push Not at hX
    constructor
    · intro h
      have h2 := (sieveIdeals_subset_idealsLe h)
      rw [idealsLe, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Nat.floor_of_nonpos hX.le] at h2
      simp only [nonpos_iff_eq_zero, absNorm_eq_zero_iff] at h2
      have hsq := (by simpa [sieveIdeals] using h : _ ∧ Squarefree a ∧ IsCoprime a c).2.1
      exact absurd h2 hsq.ne_zero
    · rintro ⟨h, -⟩
      have := (Nat.cast_nonneg (absNorm a) : (0 : ℝ) ≤ absNorm a)
      linarith

/-- The blocks `i < size ⌊K⌋` partition the starred rows of norm at most `K`. -/
theorem sum_range_rows (W : SchwartzMap ℝ ℂ) (M N K δ : ℝ) (g : Ideal 𝓔) (hK : 1 ≤ K)
    (f : Ideal 𝓔 → ℂ) :
    ∑ i ∈ range (Nat.size ⌊K⌋₊), ∑ a ∈ (block W M N K δ g i).rows, f a =
      ∑ a ∈ sieveIdeals (span {72}) K, f a := by
  classical
  have hm : 1 ≤ ⌊K⌋₊ := Nat.le_floor (by exact_mod_cast hK)
  have hmaps : ∀ a : Ideal 𝓔, a ∈ sieveIdeals (span {72}) K →
      Nat.size (absNorm a - 1) - 1 ∈ range (Nat.size ⌊K⌋₊) := by
    intro a ha
    obtain ⟨hle, hsq, -⟩ := mem_sieveIdeals'.mp ha
    have h1 : absNorm a ≤ ⌊K⌋₊ := Nat.le_floor hle
    have h2 : Nat.size (absNorm a - 1) ≤ Nat.size ⌊K⌋₊ := Nat.size_le_size (by omega)
    have h3 : 0 < Nat.size ⌊K⌋₊ := Nat.size_pos.mpr (by omega)
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrows : (block W M N K δ g i).rows = (sieveIdeals (span {72}) K).filter
      (fun a => Nat.size (absNorm a - 1) - 1 = i) := rfl
  rw [hrows]

open Classical in
/-- `a = h d` with `d = a + g ∣ g` and `(h, g) = 1`, for starred rows and a starred `g`. -/
theorem sum_sieveIdeals_split {g : Ideal 𝓔} (hg : Starred g) (K : ℝ) (f : Ideal 𝓔 → ℂ) :
    ∑ a ∈ sieveIdeals (span {72}) K, f a =
      ∑ d ∈ idealDivisors g, ∑ h ∈ (sieveIdeals (span {72}) K).filter
        (fun h => IsCoprime h g ∧ (absNorm (h * d) : ℝ) ≤ K), f (h * d) := by
  have hg0 : g ≠ ⊥ := hg.1.1
  have hmaps : ∀ a ∈ sieveIdeals (span {72}) K, a ⊔ g ∈ idealDivisors g := fun a _ =>
    (mem_idealDivisors hg0).mpr (Ideal.dvd_iff_le.mpr le_sup_right)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdg : d ∣ g := (mem_idealDivisors hg0).mp hd
  have hdS : Starred d := starred_of_dvd hg hdg
  have hd0 : d ≠ ⊥ := hdS.1.1
  symm
  refine Finset.sum_bij (fun h _ => h * d) ?_ ?_ ?_ fun _ _ => rfl
  · intro h hh
    obtain ⟨hhA, hcop, hN⟩ := Finset.mem_filter.mp hh
    obtain ⟨-, hsq, hc72⟩ := mem_sieveIdeals'.mp hhA
    have hcd : IsCoprime h d := hcop.of_isCoprime_of_dvd_right hdg
    rw [Finset.mem_filter]
    refine ⟨mem_sieveIdeals'.mpr ⟨hN, squarefree_mul_iff.mpr ⟨hcd.isRelPrime, hsq, hdS.2⟩, ?_⟩, ?_⟩
    · refine hc72.mul_left ?_
      have h6 : IsCoprime d (span {(72 : 𝓔)}) := by
        have := hdS.1.2.pow_right (n := 3)
        refine this.of_isCoprime_of_dvd_right ?_
        rw [Ideal.span_singleton_pow]
        exact span_singleton_dvd_span_singleton_iff_dvd.mpr ⟨3, by norm_num⟩
      exact h6
    · apply le_antisymm
      · exact sup_le Ideal.mul_le_right (Ideal.dvd_iff_le.mp hdg)
      · calc d = d * (h ⊔ g) := by rw [isCoprime_iff_sup_eq.mp hcop, mul_top]
          _ = d * h ⊔ d * g := Ideal.mul_sup _ _ _
          _ ≤ h * d ⊔ g := sup_le_sup (by rw [mul_comm]) Ideal.mul_le_right
  · intro h₁ _ h₂ _ h
    exact mul_right_cancel₀ hd0 h
  · intro a ha
    obtain ⟨haA, hag⟩ := Finset.mem_filter.mp ha
    obtain ⟨haN, has, ha72⟩ := mem_sieveIdeals'.mp haA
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
    refine ⟨h, Finset.mem_filter.mpr ⟨mem_sieveIdeals'.mpr ⟨?_, has.squarefree_of_dvd hhd,
      ha72.of_isCoprime_of_dvd_left hhd⟩, hcop, by rwa [mul_comm]⟩, mul_comm _ _⟩
    exact ((absNorm_le_absNorm_mul has.ne_zero).2).trans haN

/-- `s = (2) λ` is squarefree, prime to every good ideal. -/
theorem sixRad_squarefree : Squarefree sixRad := by
  have h2 : Prime (span {(2 : 𝓔)}) := by
    rw [prime_span_singleton_iff]
    simpa using (ReflectionTwist.neg_two_prime).neg
  have hc : IsCoprime (span {(2 : 𝓔)}) lambdaIdeal := by
    refine isCoprime_of_natCast_mem (m := 2) (n := 3) ?_ ?_ (by norm_num)
    · simp
    · have := lambdaIdeal_dvd_three
      rw [Ideal.dvd_iff_le, span_singleton_le_iff_mem] at this
      simpa using this
  exact squarefree_mul_iff.mpr ⟨hc.isRelPrime, h2.squarefree, lambdaIdeal_prime.squarefree⟩

theorem isCoprime_sixRad {a : Ideal 𝓔} (ha : AwayFromSix a) : IsCoprime a sixRad := by
  refine IsCoprime.mul_right ?_ ?_
  · exact ha.2.of_isCoprime_of_dvd_right
      (span_singleton_dvd_span_singleton_iff_dvd.mpr ⟨3, by norm_num⟩)
  · exact ha.coprime_three.of_isCoprime_of_dvd_right lambdaIdeal_dvd_three

end Masullo.QRH.MeanSquare
