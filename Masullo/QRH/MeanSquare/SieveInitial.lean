import Masullo.QRH.MeanSquare.SieveQuadraticPoisson
import Masullo.QRH.MeanSquare.SieveRowEnlargement
import Masullo.QRH.MeanSquare.SieveCharacters
import Masullo.QRH.MeanSquare.Majorant

/-!
# The initial estimate `(E₂)` for the Eisenstein family

For GL, arXiv:1112.1642v2, §4, Lemma 4.2, use the Eisenstein product
identity [(E1)](../../../docs/gl-sieve/examples.md#eq-e1) and the smoothed estimate in [§4, (7)](../../../docs/gl-sieve/report.md#eq-7). Majorise the rows of the shell `(M, 2M]` by
all elements `y` prime to `λ`, weighted by `P(N y / 2M)` for the band-limited majorant `P`.
Opening the square leaves, for each pair of columns `b, c`, the weighted sum of
`χ_b χ_c`. On the diagonal it is `O(M)`. Off the diagonal, with `j = b + c`, `b = j b'` and
`c = j c'`, the product identity turns it into a sum of the primitive character `χ_{b'c'}` over
elements prime to `jλ`; Möbius inversion over the divisors of `jλ` and the bound for smoothed
sums of primitive ray characters give `O(N^{1+η})`. With `O(N)` columns this is
`(E₂)`: the bound `(MN)^η (M + N²)`.
-/

noncomputable section

open NumberField Ideal UniqueFactorizationMonoid
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

/-! ### Values of the family characters -/

lemma conj_quadraticIdealCharacter {n : Ideal 𝓔} (hn : AwayFromSix n) (a : Ideal 𝓔) :
    conj (quadraticIdealCharacter hn a) = quadraticIdealCharacter hn a := by
  by_cases h : a ≠ 0 ∧ IsCoprime a (quadraticConductor n)
  · have hsq := quadraticIdealCharacter_sq hn h.1 h.2
    rw [sq] at hsq
    rcases mul_self_eq_one_iff.mp hsq with h1 | h1 <;> rw [h1] <;> simp
  · have h0 : quadraticIdealCharacter hn a = 0 := by
      by_contra h0
      exact h (((quadraticIdealCharacter_isRay hn).2.1 a).mp h0)
    rw [h0, map_zero]

lemma conj_familyEntry (a b : Ideal 𝓔) : conj (familyEntry a b) = familyEntry a b := by
  unfold familyEntry eisensteinQuadraticCharacter
  split_ifs <;> exact conj_quadraticIdealCharacter _ _

/-! ### Sums over the multiples of an ideal -/

lemma elementNorm_mul (x y : 𝓔) : elementNorm (x * y) = elementNorm x * elementNorm y := by
  rw [elementNorm, elementNorm, elementNorm, ← span_singleton_mul_span_singleton, map_mul]

open Classical in
/-- Substituting `y = g y'` with `(g) = d`: the sum over the multiples of `d` is the sum at
scale `X / N d`, twisted by `χ d`. -/
lemma tsum_dvd_eq (P : ℝ → ℂ) (χ : Ideal 𝓔 →*₀ ℂ) {d : Ideal 𝓔} (hd : d ≠ ⊥) (X : ℝ) :
    ∑' y : 𝓔, (if d ∣ span {y} then P (elementNorm y / X) * χ (span {y}) else 0) =
      χ d * ∑' y : 𝓔, P (elementNorm y / (X / absNorm d)) * χ (span {y}) := by
  have hg : generator d ≠ 0 := by
    intro h0; apply hd; rw [← span_generator d, h0, span_singleton_eq_bot]
  have hinj : Function.Injective (fun y : 𝓔 => generator d * y) := mul_right_injective₀ hg
  rw [← hinj.tsum_eq, ← tsum_mul_left]
  · congr 1
    ext y
    have hdvd : d ∣ span {generator d * y} := by
      rw [← span_singleton_mul_span_singleton, span_generator]; exact dvd_mul_right _ _
    simp only [hdvd, ↓reduceIte]
    rw [elementNorm_mul,
      ← span_singleton_mul_span_singleton, map_mul, span_generator, elementNorm, span_generator,
      div_div_eq_mul_div]
    push_cast
    rw [mul_comm (elementNorm y : ℝ)]
    ring
  · intro y hy
    by_cases h : d ∣ span {y}
    · rw [← span_generator d, span_singleton_dvd_span_singleton_iff_dvd] at h
      obtain ⟨y', rfl⟩ := h
      exact ⟨y', rfl⟩
    · exact absurd (by simp [h]) hy

/-! ### Products of two columns -/

lemma quadraticIdealCharacter_congr {n m : Ideal 𝓔} (h : n = m) (hn : AwayFromSix n)
    (hm : AwayFromSix m) : quadraticIdealCharacter hn = quadraticIdealCharacter hm := by
  subst h; rfl

lemma norm_idealMoebius_le (a : Ideal 𝓔) : ‖(idealMoebius a : ℂ)‖ ≤ 1 := by
  unfold idealMoebius
  split
  · rw [Int.cast_pow, Int.cast_neg, Int.cast_one, norm_pow, norm_neg, norm_one, one_pow]
  · simp

private lemma away_of_dvd' {a n : Ideal 𝓔} (hn : AwayFromSix n) (h : a ∣ n) : AwayFromSix a :=
  ⟨ne_zero_of_dvd_ne_zero hn.1 h, hn.2.of_isCoprime_of_dvd_left h⟩

private lemma AwayFromSix.coprime_lambda {n : Ideal 𝓔} (hn : AwayFromSix n) :
    IsCoprime n lambdaIdeal :=
  hn.coprime_three.of_isCoprime_of_dvd_right lambdaIdeal_dvd_three

open Classical in
/-- The product identity [(E1)](../../../docs/gl-sieve/examples.md#eq-e1) restricted to ideals prime to `λ`. -/
lemma quadraticIdealCharacter_mul_common_lambda {j b c : Ideal 𝓔} (hj : AwayFromSix j)
    (hb : AwayFromSix b) (hc : AwayFromSix c) (a : Ideal 𝓔) :
    quadraticIdealCharacter (hj.mul hb) a * quadraticIdealCharacter (hj.mul hc) a *
        (if IsCoprime a lambdaIdeal then 1 else 0) =
      quadraticIdealCharacter (hb.mul hc) a * (if IsCoprime a (j * lambdaIdeal) then 1 else 0) := by
  rw [quadraticIdealCharacter_mul_common hj hb hc a, mul_assoc]
  congr 1
  by_cases hl : IsCoprime a lambdaIdeal
  · by_cases hja : IsCoprime a j
    · simp [hl, hja, hja.mul_right hl]
    · have : ¬ IsCoprime a (j * lambdaIdeal) := fun h => hja h.of_mul_right_left
      simp [hl, hja, this]
  · have : ¬ IsCoprime a (j * lambdaIdeal) := fun h => hl h.of_mul_right_right
    simp [hl, this]

open Classical in
/-- Off the diagonal, the weighted sum of `χ_b χ_c` over the elements prime to `λ` is
`O(Y^{1+s})` for columns of norm at most `Y`, uniformly in the scale `X ≥ 1`. -/
theorem exists_norm_tsum_pair_le {P : 𝓢(ℝ, ℂ)} (hP : IsBandLimited P) {s : ℝ} (hs : 0 < s) :
    ∃ C ≥ (0 : ℝ), ∀ b c : Ideal 𝓔, Starred b → Starred c → b ≠ c → ∀ Y : ℝ,
      (absNorm b : ℝ) ≤ Y → (absNorm c : ℝ) ≤ Y → ∀ X : ℝ, 1 ≤ X →
        ‖∑' y : 𝓔, P (elementNorm y / X) * (if IsCoprime (span {y}) lambdaIdeal then 1 else 0) *
          (familyEntry (span {y}) b * familyEntry (span {y}) c)‖ ≤ C * Y * Y ^ s := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_tsum_ray_le hP
  obtain ⟨B, hB0, hB⟩ := exists_norm_tsum_le_of_band hP
  obtain ⟨D, hD0, hD⟩ := two_pow_card_normalizedFactors_le hs
  refine ⟨D * 3 ^ s * A * √3, by positivity, fun b c hb hc hbc Y hbY hcY X hX => ?_⟩
  have hPn : Summable fun y : 𝓔 => ‖P (elementNorm y / X)‖ :=
    summable_norm_iff.mpr (hB X hX).1
  obtain ⟨b', hb'⟩ : b ⊔ c ∣ b := dvd_iff_le.mpr le_sup_left
  obtain ⟨c', hc'⟩ : b ⊔ c ∣ c := dvd_iff_le.mpr le_sup_right
  set j := b ⊔ c with hjdef
  have hj : AwayFromSix j := away_of_dvd' hb.1 ⟨b', hb'⟩
  have hb'a : AwayFromSix b' := away_of_dvd' hb.1 (Dvd.intro_left _ hb'.symm)
  have hc'a : AwayFromSix c' := away_of_dvd' hc.1 (Dvd.intro_left _ hc'.symm)
  have hsup : b' ⊔ c' = ⊤ := by
    apply mul_left_cancel₀ hj.1
    rw [Ideal.mul_sup, ← hb', ← hc', mul_top]
  have hbc' : IsCoprime b' c' := isCoprime_iff_sup_eq.mpr hsup
  have hv : Starred (b' * c') := ⟨hb'a.mul hc'a, squarefree_mul_iff.mpr ⟨hbc'.isRelPrime,
    hb.2.squarefree_of_dvd (Dvd.intro_left _ hb'.symm),
    hc.2.squarefree_of_dvd (Dvd.intro_left _ hc'.symm)⟩⟩
  have hvtop : b' * c' ≠ ⊤ := by
    intro h
    have h1 : b' = ⊤ := eq_top_iff.mpr (h ▸ (mul_le_left : b' * c' ≤ b'))
    have h2 : c' = ⊤ := eq_top_iff.mpr (h ▸ (mul_le_right : b' * c' ≤ c'))
    apply hbc
    rw [hb', hc', h1, h2]
  set f := quadraticConductor (b' * c')
  have hf : f ≠ ⊤ := by
    intro h
    apply hvtop
    have : b' * c' ∣ f := dvd_quadraticConductor (b' * c')
    rw [h] at this
    exact eq_top_iff.mpr (le_of_dvd this)
  have hχb : ∀ a, familyEntry a b = quadraticIdealCharacter (hj.mul hb'a) a := fun a => by
    rw [familyEntry, eisensteinQuadraticCharacter_of_good hb.1,
      quadraticIdealCharacter_congr hb' hb.1 (hj.mul hb'a)]
  have hχc : ∀ a, familyEntry a c = quadraticIdealCharacter (hj.mul hc'a) a := fun a => by
    rw [familyEntry, eisensteinQuadraticCharacter_of_good hc.1,
      quadraticIdealCharacter_congr hc' hc.1 (hj.mul hc'a)]
  set χ := quadraticIdealCharacter (hb'a.mul hc'a)
  have hg0 : j * lambdaIdeal ≠ ⊥ := mul_ne_zero hj.1 lambdaIdeal_prime.ne_zero
  set F := (normalizedFactors (j * lambdaIdeal)).toFinset
  have hterm : ∀ y : 𝓔, P (elementNorm y / X) * (if IsCoprime (span {y}) lambdaIdeal then 1 else 0) *
      (familyEntry (span {y}) b * familyEntry (span {y}) c) =
      ∑ t ∈ F.powerset, (if ∏ Q ∈ t, Q ∣ span {y} then P (elementNorm y / X) * χ (span {y})
        else 0) * (idealMoebius (∏ Q ∈ t, Q) : ℂ) := by
    intro y
    rw [hχb, hχc, mul_assoc, mul_comm (ite _ _ _), quadraticIdealCharacter_mul_common_lambda hj hb'a hc'a,
      ← sum_moebius_dvd hg0 y, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  have hsum : ∀ t ∈ F.powerset, Summable fun y : 𝓔 =>
      (if ∏ Q ∈ t, Q ∣ span {y} then P (elementNorm y / X) * χ (span {y}) else 0) *
        (idealMoebius (∏ Q ∈ t, Q) : ℂ) := by
    intro t _
    refine Summable.of_norm_bounded hPn fun y => ?_
    rw [norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (norm_idealMoebius_le _)).trans ?_
    split_ifs
    · rw [norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_quadraticIdealCharacter_le _ _)
    · rw [norm_zero]; exact norm_nonneg _
  have hprod : ∀ t ∈ F.powerset, ∏ Q ∈ t, Q ≠ ⊥ := fun t ht =>
    Finset.prod_ne_zero_iff.mpr fun Q hQ =>
      (prime_of_normalized_factor Q
        (Multiset.mem_toFinset.mp (Finset.mem_powerset.mp ht hQ))).ne_zero
  rw [tsum_congr hterm, Summable.tsum_finsetSum hsum]
  have hF : ∀ t ∈ F.powerset, ‖∑' y : 𝓔, (if ∏ Q ∈ t, Q ∣ span {y} then
      P (elementNorm y / X) * χ (span {y}) else 0) * (idealMoebius (∏ Q ∈ t, Q) : ℂ)‖ ≤
      A * √(absNorm f : ℝ) := by
    intro t ht
    rw [tsum_mul_right, tsum_dvd_eq _ _ (hprod t ht), norm_mul, norm_mul]
    have hX' : 0 < X / absNorm (∏ Q ∈ t, Q) := div_pos (by linarith) (by
      exact_mod_cast Nat.pos_of_ne_zero (by rw [Ne, absNorm_eq_zero_iff]; exact hprod t ht))
    have h := (hA f χ (quadraticIdealCharacter_isRay _) (quadraticIdealCharacter_prime_tests hv)
      hf _ hX').2
    calc _ ≤ 1 * (A * √(absNorm f : ℝ)) * 1 := by
          gcongr
          · exact norm_quadraticIdealCharacter_le _ _
          · exact norm_idealMoebius_le _
      _ = _ := by ring
  have hpos : ∀ {a : Ideal 𝓔}, a ≠ ⊥ → 0 < absNorm a := fun h =>
    Nat.pos_of_ne_zero (by rw [Ne, absNorm_eq_zero_iff]; exact h)
  have hY0 : 0 ≤ Y := (Nat.cast_nonneg _).trans hbY
  have hNj : (absNorm j : ℝ) ≤ Y := le_trans (by
    exact_mod_cast Nat.le_of_dvd (hpos hb.1.1) (absNorm_dvd_absNorm_of_le le_sup_left)) hbY
  have hNg : (absNorm (j * lambdaIdeal) : ℝ) ≤ 3 * Y := by
    rw [map_mul, absNorm_lambdaIdeal]; push_cast; linarith
  have hNb' : (absNorm b' : ℝ) ≤ Y := le_trans (by
    exact_mod_cast Nat.le_of_dvd (hpos hb.1.1)
      (absNorm_dvd_absNorm_of_le (hb' ▸ mul_le_right))) hbY
  have hNc' : (absNorm c' : ℝ) ≤ Y := le_trans (by
    exact_mod_cast Nat.le_of_dvd (hpos hc.1.1)
      (absNorm_dvd_absNorm_of_le (hc' ▸ mul_le_right))) hcY
  have hNf : (absNorm f : ℝ) ≤ 3 * (Y * Y) := by
    have h := absNorm_quadraticConductor_le (b' * c')
    rw [map_mul] at h
    have h' : (absNorm f : ℝ) ≤ 3 * ((absNorm b' : ℝ) * absNorm c') := by exact_mod_cast h
    nlinarith [(Nat.cast_nonneg (absNorm b') : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (absNorm c') : (0 : ℝ) ≤ _)]
  have hsqf : √(absNorm f : ℝ) ≤ √3 * Y := by
    calc √(absNorm f : ℝ) ≤ √(3 * (Y * Y)) := Real.sqrt_le_sqrt hNf
      _ = √3 * Y := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul_self hY0]
  have hgsq : Squarefree (j * lambdaIdeal) := squarefree_mul_iff.mpr
    ⟨hj.coprime_lambda.isRelPrime, hb.2.squarefree_of_dvd ⟨b', hb'⟩,
      lambdaIdeal_prime.squarefree⟩
  have hcard : ((F.powerset.card : ℕ) : ℝ) ≤ D * 3 ^ s * Y ^ s := by
    rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    calc (2 : ℝ) ^ F.card ≤ 2 ^ Multiset.card (normalizedFactors (j * lambdaIdeal)) :=
          pow_le_pow_right₀ (by norm_num) (Multiset.toFinset_card_le _)
      _ ≤ D * (absNorm (j * lambdaIdeal) : ℝ) ^ s := hD _ hg0 hgsq
      _ ≤ D * (3 * Y) ^ s := by gcongr
      _ = D * 3 ^ s * Y ^ s := by rw [Real.mul_rpow (by norm_num) hY0, mul_assoc]
  calc _ ≤ ∑ t ∈ F.powerset, A * √(absNorm f : ℝ) := (norm_sum_le _ _).trans
        (Finset.sum_le_sum hF)
    _ = (F.powerset.card : ℝ) * (A * √(absNorm f : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D * 3 ^ s * Y ^ s) * (A * (√3 * Y)) := by gcongr
    _ = D * 3 ^ s * A * √3 * Y * Y ^ s := by ring

private lemma norm_eq_re {z : ℂ} (him : z.im = 0) (hre : 0 ≤ z.re) : ‖z‖ = z.re := by
  conv_lhs => rw [← Complex.re_add_im z, him]
  simp [abs_of_nonneg hre]

open Classical in
/-- On the diagonal the weighted sum is at most the unweighted sum of `P(N y / X)`. -/
lemma norm_tsum_diag_le {P : 𝓢(ℝ, ℂ)} (him : ∀ x, (P x).im = 0)
    (hre : ∀ x, 0 ≤ x → 0 ≤ (P x).re) {X : ℝ} (hX : 0 < X)
    (hs : Summable fun y : 𝓔 => P (elementNorm y / X)) (b : Ideal 𝓔) :
    ‖∑' y : 𝓔, P (elementNorm y / X) * (if IsCoprime (span {y}) lambdaIdeal then 1 else 0) *
      (familyEntry (span {y}) b * familyEntry (span {y}) b)‖ ≤
      ‖∑' y : 𝓔, P (elementNorm y / X)‖ := by
  have hP : ∀ y : 𝓔, ‖P (elementNorm y / X)‖ = (P (elementNorm y / X)).re := fun y =>
    norm_eq_re (him _) (hre _ (by positivity))
  have hn : Summable fun y : 𝓔 => ‖P (elementNorm y / X)‖ := summable_norm_iff.mpr hs
  have hle : ∀ y : 𝓔, ‖P (elementNorm y / X) * (if IsCoprime (span {y}) lambdaIdeal then 1 else 0) *
      (familyEntry (span {y}) b * familyEntry (span {y}) b)‖ ≤ ‖P (elementNorm y / X)‖ := by
    intro y
    rw [norm_mul, norm_mul, norm_mul]
    have h1 : ‖(if IsCoprime (span {y}) lambdaIdeal then 1 else 0 : ℂ)‖ ≤ 1 := by
      split <;> simp
    have h2 := norm_familyEntry_le (span {y}) b
    calc _ ≤ ‖P (elementNorm y / X)‖ * 1 * (1 * 1) := by gcongr
      _ = _ := by ring
  calc _ ≤ ∑' y : 𝓔, ‖P (elementNorm y / X)‖ :=
        (norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hn)).trans
          (Summable.tsum_le_tsum hle (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hle hn) hn)
    _ = (∑' y : 𝓔, P (elementNorm y / X)).re := by
        rw [Complex.re_tsum hs]; exact tsum_congr hP
    _ ≤ _ := Complex.re_le_norm _

open Classical in
/-- Opening the square: the weighted mean square of a column combination is at most the sum
over pairs of columns of `|z_b| |z_c|` times the norm of the weighted sum of `χ_b χ_c`. -/
lemma tsum_weight_norm_sq_le {P : 𝓢(ℝ, ℂ)} (him : ∀ x, (P x).im = 0) {X : ℝ}
    (hn : Summable fun y : 𝓔 => ‖P (elementNorm y / X)‖) (cols : Finset (Ideal 𝓔))
    (z : Ideal 𝓔 → ℂ) :
    ∑' y : 𝓔, (P (elementNorm y / X)).re * (if IsCoprime (span {y}) lambdaIdeal then 1 else 0) *
        ‖∑ b ∈ cols, z b * familyEntry (span {y}) b‖ ^ 2 ≤
      ∑ b ∈ cols, ∑ c ∈ cols, ‖z b‖ * ‖z c‖ *
        ‖∑' y : 𝓔, P (elementNorm y / X) * (if IsCoprime (span {y}) lambdaIdeal then 1 else 0) *
          (familyEntry (span {y}) b * familyEntry (span {y}) c)‖ := by
  set ι : 𝓔 → ℂ := fun y => if IsCoprime (span {y}) lambdaIdeal then 1 else 0
  set G : Ideal 𝓔 → Ideal 𝓔 → 𝓔 → ℂ := fun b c y =>
    P (elementNorm y / X) * ι y * (familyEntry (span {y}) b * familyEntry (span {y}) c)
  have hι : ∀ y, ‖ι y‖ ≤ 1 := fun y => by simp only [ι]; split <;> simp
  have hG : ∀ b c, Summable (G b c) := fun b c => by
    refine Summable.of_norm_bounded hn fun y => ?_
    simp only [G, norm_mul]
    have h1 := norm_familyEntry_le (span {y}) b
    have h2 := norm_familyEntry_le (span {y}) c
    calc _ ≤ ‖P (elementNorm y / X)‖ * 1 * (1 * 1) := by gcongr; exact hι y
      _ = _ := by ring
  have hP : ∀ y : 𝓔, (((P (elementNorm y / X)).re : ℝ) : ℂ) = P (elementNorm y / X) := fun y =>
    Complex.ext (by simp) (by simp [him])
  have hιr : ∀ y : 𝓔, (((if IsCoprime (span {y}) lambdaIdeal then 1 else 0 : ℝ)) : ℂ) = ι y :=
    fun y => by simp only [ι]; split <;> simp
  have hpt : ∀ y : 𝓔, (((P (elementNorm y / X)).re *
      (if IsCoprime (span {y}) lambdaIdeal then 1 else 0) *
        ‖∑ b ∈ cols, z b * familyEntry (span {y}) b‖ ^ 2 : ℝ) : ℂ) =
      ∑ b ∈ cols, ∑ c ∈ cols, z b * conj (z c) * G b c y := by
    intro y
    have hsq : ((‖∑ b ∈ cols, z b * familyEntry (span {y}) b‖ ^ 2 : ℝ) : ℂ) =
        (∑ b ∈ cols, z b * familyEntry (span {y}) b) *
          ∑ c ∈ cols, conj (z c) * familyEntry (span {y}) c := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [map_mul, conj_familyEntry]
    push_cast [Complex.ofReal_mul]
    rw [hP, hιr, ← Complex.ofReal_pow, hsq, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [G]
    ring
  have hreal := le_abs_self (∑' y : 𝓔, (P (elementNorm y / X)).re *
      (if IsCoprime (span {y}) lambdaIdeal then 1 else 0) *
        ‖∑ b ∈ cols, z b * familyEntry (span {y}) b‖ ^ 2)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_tsum, tsum_congr hpt,
    Summable.tsum_finsetSum fun b _ => summable_sum fun c _ => (hG b c).mul_left _] at hreal
  refine hreal.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_))
  rw [Summable.tsum_finsetSum fun c _ => (hG b c).mul_left _]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => ?_)
  rw [tsum_mul_left, norm_mul, norm_mul, Complex.norm_conj]

/-! ### The initial estimate -/

private lemma starred_of_mem_sieveShell {N : ℝ} (hN : 0 ≤ N) {b : Ideal 𝓔}
    (hb : b ∈ sieveShell N) : Starred b ∧ (absNorm b : ℝ) ≤ 2 * N := by
  classical
  simp only [sieveShell, Finset.mem_filter] at hb
  obtain ⟨hle, hsq, hc⟩ := (mem_sieveIdeals (by linarith)).mp hb.1
  exact ⟨⟨⟨hsq.ne_zero, hc.of_isCoprime_of_dvd_right
    (span_singleton_dvd_span_singleton_iff_dvd.mpr ⟨12, by norm_num⟩)⟩, hsq⟩, hle⟩

private lemma sieveShell_subset_idealsLe (N : ℝ) : sieveShell N ⊆ idealsLe (2 * N) := by
  classical
  exact (Finset.filter_subset _ _).trans sieveIdeals_subset_idealsLe

open Classical in
/-- The initial estimate `(E₂)` of Goldmakher–Louvel, §4, for the Eisenstein family. -/
theorem shellExponent_two : ShellExponent 2 := by
  intro η hη
  obtain ⟨P, him, hre, hone, hband⟩ := exists_transferMajorant
  obtain ⟨B, hB0, hB⟩ := exists_norm_tsum_le_of_band hband
  obtain ⟨C, hC0, hC⟩ := exists_norm_tsum_pair_le hband hη
  obtain ⟨K, hK⟩ := exists_card_idealsLe_le
  have hK0 : 0 ≤ K := by
    have := hK 1 le_rfl; rw [mul_one] at this; exact (Nat.cast_nonneg _).trans this
  refine ⟨2 * B + 4 * C * K * 2 ^ η, by positivity, fun M N hM hN z => ?_⟩
  set X := 2 * M with hXdef
  have hX : 1 ≤ X := by linarith
  set Y := 2 * N with hYdef
  have hY0 : 0 ≤ Y := by linarith
  obtain ⟨hsP, hBX⟩ := hB X hX
  have hn : Summable fun y : 𝓔 => ‖P (elementNorm y / X)‖ := summable_norm_iff.mpr hsP
  set cols := sieveShell N
  set S : Ideal 𝓔 → ℂ := fun a => ∑ b ∈ cols, z b * familyEntry a b
  set w : 𝓔 → ℝ := fun y =>
    (P (elementNorm y / X)).re * (if IsCoprime (span {y}) lambdaIdeal then 1 else 0)
  have hw0 : ∀ y, 0 ≤ w y := fun y =>
    mul_nonneg (hre _ (by positivity)) (by split <;> norm_num)
  have hwle : ∀ y, w y ≤ ‖P (elementNorm y / X)‖ := fun y => by
    simp only [w]
    split
    · rw [mul_one]; exact Complex.re_le_norm _
    · rw [mul_zero]; exact norm_nonneg _
  have hSle : ∀ a, ‖S a‖ ≤ ∑ b ∈ cols, ‖z b‖ := fun a =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
      rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (norm_familyEntry_le _ _))
  have hsum : Summable fun y : 𝓔 => w y * ‖S (span {y})‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun y => mul_nonneg (hw0 y) (sq_nonneg _))
      (fun y => mul_le_mul (hwle y) (pow_le_pow_left₀ (norm_nonneg _) (hSle _) 2)
        (sq_nonneg _) (norm_nonneg _)) (hn.mul_right _)
  -- Majorize the rows by all elements prime to `λ`.
  have hrows : ∑ a ∈ sieveShell M, ‖S a‖ ^ 2 ≤ ∑' y : 𝓔, w y * ‖S (span {y})‖ ^ 2 := by
    have hinj : Set.InjOn generator (sieveShell M : Set (Ideal 𝓔)) := fun a _ a' _ h => by
      rw [← span_generator a, ← span_generator a', h]
    calc ∑ a ∈ sieveShell M, ‖S a‖ ^ 2
        ≤ ∑ a ∈ sieveShell M, w (generator a) * ‖S (span {generator a})‖ ^ 2 := by
          refine Finset.sum_le_sum fun a ha => ?_
          obtain ⟨⟨hstar, -⟩, hle⟩ := starred_of_mem_sieveShell (by linarith) ha
          rw [span_generator]
          refine le_mul_of_one_le_left (sq_nonneg _) ?_
          simp only [w, span_generator, hstar.coprime_lambda, ↓reduceIte, mul_one]
          refine hone _ ⟨by positivity, ?_⟩
          rw [elementNorm, span_generator, div_le_one (by linarith)]
          exact hle
      _ = ∑ y ∈ (sieveShell M).image generator, w y * ‖S (span {y})‖ ^ 2 :=
          (Finset.sum_image (f := fun y => w y * ‖S (span {y})‖ ^ 2) hinj).symm
      _ ≤ _ := hsum.sum_le_tsum _ fun y _ => mul_nonneg (hw0 y) (sq_nonneg _)
  -- Bound each pair of columns.
  have hpair : ∀ b ∈ cols, ∀ c ∈ cols,
      ‖∑' y : 𝓔, P (elementNorm y / X) * (if IsCoprime (span {y}) lambdaIdeal then 1 else 0) *
        (familyEntry (span {y}) b * familyEntry (span {y}) c)‖ ≤
        (if b = c then B * X else 0) + C * Y * Y ^ η := by
    intro b hb c hc
    obtain ⟨hbs, hbY⟩ := starred_of_mem_sieveShell (by linarith) hb
    obtain ⟨hcs, hcY⟩ := starred_of_mem_sieveShell (by linarith) hc
    have hCY : 0 ≤ C * Y * Y ^ η := by positivity
    split_ifs with hbc
    · subst hbc
      exact (norm_tsum_diag_le him hre (by linarith) hsP b).trans (by linarith)
    · rw [zero_add]; exact hC b c hbs hcs hbc Y hbY hcY X hX
  set Z := ∑ b ∈ cols, ‖z b‖ ^ 2
  set K' := C * Y * Y ^ η
  have hZ0 : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK'0 : 0 ≤ K' := by positivity
  have hexpand : ∑ b ∈ cols, ∑ c ∈ cols, ‖z b‖ * ‖z c‖ * ((if b = c then B * X else 0) + K') =
      B * X * Z + K' * (∑ b ∈ cols, ‖z b‖) ^ 2 := by
    simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq]
    rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
    congr 1
    · refine Finset.sum_congr rfl fun b hb => ?_
      simp only [hb, ↓reduceIte]; ring
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ => by ring
  have hcard : (cols.card : ℝ) ≤ K * Y :=
    (Nat.cast_le.mpr (Finset.card_le_card (sieveShell_subset_idealsLe N))).trans
      (hK Y (by linarith))
  have hE : 1 ≤ (M * N) ^ η := Real.one_le_rpow (by nlinarith) hη.le
  have hYη : Y ^ η ≤ 2 ^ η * (M * N) ^ η := by
    rw [hYdef, Real.mul_rpow (by norm_num) (by linarith)]
    gcongr
    nlinarith
  have hfin : B * X * Z + K' * (cols.card * Z) ≤
      (2 * B + 4 * C * K * 2 ^ η) * (M * N) ^ η * (M + N ^ (2 : ℝ)) * Z := by
    rw [Real.rpow_two]
    have h1 : B * X * Z ≤ 2 * B * (M * N) ^ η * M * Z := by
      rw [hXdef]
      have : B * (2 * M) ≤ 2 * B * (M * N) ^ η * M := by
        nlinarith [mul_le_mul_of_nonneg_left hE (by positivity : (0:ℝ) ≤ 2 * B * M)]
      exact mul_le_mul_of_nonneg_right this hZ0
    have h2 : K' * (cols.card * Z) ≤ 4 * C * K * 2 ^ η * (M * N) ^ η * N ^ 2 * Z := by
      have hc : K' * cols.card ≤ C * Y * (2 ^ η * (M * N) ^ η) * (K * Y) := by
        simp only [K']
        gcongr
      have : C * Y * (2 ^ η * (M * N) ^ η) * (K * Y) =
          4 * C * K * 2 ^ η * (M * N) ^ η * N ^ 2 := by rw [hYdef]; ring
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hc.trans this.le) hZ0
    have h3 : 0 ≤ (M * N) ^ η := by positivity
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 4 * C * K * 2 ^ η) h3)
      (by linarith : (0:ℝ) ≤ M)) hZ0, mul_nonneg (mul_nonneg (mul_nonneg hB0 h3)
      (sq_nonneg N)) hZ0]
  calc _ ≤ ∑' y : 𝓔, w y * ‖S (span {y})‖ ^ 2 := hrows
    _ ≤ _ := tsum_weight_norm_sq_le him hn cols z
    _ ≤ ∑ b ∈ cols, ∑ c ∈ cols, ‖z b‖ * ‖z c‖ * ((if b = c then B * X else 0) + K') :=
        Finset.sum_le_sum fun b hb => Finset.sum_le_sum fun c hc =>
          mul_le_mul_of_nonneg_left (hpair b hb c hc) (by positivity)
    _ = B * X * Z + K' * (∑ b ∈ cols, ‖z b‖) ^ 2 := hexpand
    _ ≤ B * X * Z + K' * (cols.card * Z) := by
        gcongr; exact sq_sum_le_card_mul_sum_sq
    _ ≤ _ := hfin

/-- `EisensteinGoldmakherLouvel` from Theorem 4.3 of Goldmakher–Louvel alone: the initial
estimate and row enlargement are proved. -/
theorem eisensteinGoldmakherLouvel_of_theoremFourThreeStep (h43 : TheoremFourThreeStep) :
    EisensteinGoldmakherLouvel :=
  eisensteinGoldmakherLouvel_of_obligations shellExponent_two h43 rowEnlargement

end Masullo.QRH.MeanSquare
