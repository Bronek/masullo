import Masullo.QRH.MeanSquare.SieveWeight
import Masullo.QRH.MeanSquare.SieveQuadraticPoisson

/-!
# Exact Poisson formulas on ideals

The Eisenstein Poisson formulae [(E2)](../../../docs/gl-sieve/examples.md#eq-e2) and [(E3)](../../../docs/gl-sieve/examples.md#eq-e3) sum over nonzero ideals.
Both come from `hasSum_twisted_poisson`: the element sum over `𝓔` is the ideal sum counted
`|𝓔ˣ|` times, plus the term at zero.

* The untwisted formula gives `Σ_a f(N a / V) = V · zeroMode f - f(0)/|𝓔ˣ| + V Σ_j 𝒯f(V N j)`
  (`hasSum_ideal_poisson`).
* For a real ray character `χ` modulo `f ≠ 1` passing the prime tests,
  `Σ_a χ(a) W(N a / X) = (X / N f) G Σ_j χ(j) 𝒯W(X N j / N f)` with the Gauss sum
  `G = rayGauss f χ` (`hasSum_ray_poisson`).
* The smoothed estimate gives `|Σ_a χ(a) W(N a / X)| ≤ C √N f` uniformly in `X > 0`, for any
  Schwartz weight (`exists_norm_ray_sum_le`), from the dyadic count
  `Σ_{k ≠ 0} |𝒯W(w N k)| ≪_W 1 / w` (`exists_sum_norm_transform_le`).
-/

noncomputable section

open NumberField Ideal
open scoped SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

/-! ### Elements and ideals -/

lemma generator_ne_zero' {a : Ideal 𝓔} (ha : a ≠ ⊥) : generator a ≠ 0 := by
  intro h
  apply ha
  rw [← span_generator a, h, span_singleton_eq_bot]

/-- Nonzero elements are generators of nonzero ideals times units. -/
def elementEquiv : {a : Ideal 𝓔 // a ≠ ⊥} × 𝓔ˣ ≃ {y : 𝓔 // y ≠ 0} :=
  Equiv.ofBijective
    (fun p => ⟨generator p.1.1 * p.2, mul_ne_zero (generator_ne_zero' p.1.2) p.2.ne_zero⟩)
    (by
      constructor
      · rintro ⟨⟨a, ha⟩, u⟩ ⟨⟨b, hb⟩, v⟩ h
        simp only [Subtype.mk.injEq] at h
        have hab : a = b := by
          rw [← span_generator a, ← span_generator b,
            ← span_singleton_mul_right_unit u.isUnit, h, span_singleton_mul_right_unit v.isUnit]
        subst hab
        have huv : u = v := Units.ext (mul_left_cancel₀ (generator_ne_zero' ha) h)
        rw [huv]
      · rintro ⟨y, hy⟩
        have hs : span {y} ≠ ⊥ := by rwa [Ne, span_singleton_eq_bot]
        have hass : Associated (generator (span {y})) y := by
          rw [← span_singleton_eq_span_singleton, span_generator]
        obtain ⟨u, hu⟩ := hass
        exact ⟨(⟨span {y}, hs⟩, u), Subtype.ext hu⟩)

lemma span_elementEquiv (p : {a : Ideal 𝓔 // a ≠ ⊥} × 𝓔ˣ) :
    span {(elementEquiv p).1} = p.1.1 := by
  change span {generator p.1.1 * p.2} = _
  rw [span_singleton_mul_right_unit p.2.isUnit, span_generator]

lemma hasSum_prod_fst {α β : Type*} [Fintype β] {F : α → ℂ} {s : ℂ} (h : HasSum F s) :
    HasSum (fun p : α × β => F p.1) (Fintype.card β • s) := by
  classical
  have hsplit : (fun p : α × β => F p.1) =
      fun p => ∑ b : β, if p.2 = b then F p.1 else 0 := by
    funext p
    rw [Finset.sum_ite_eq]
    simp
  rw [hsplit, ← Finset.card_univ, ← Finset.sum_const]
  refine hasSum_sum fun b _ => ?_
  have hinj : Function.Injective (fun a : α => (a, b)) := fun x y h => (Prod.ext_iff.mp h).1
  refine (hinj.hasSum_iff fun p hp => ?_).mp (by convert h using 1; funext a; simp)
  have : p.2 ≠ b := fun h' => hp ⟨p.1, by rw [← h']⟩
  simp [this]

/-- A sum over nonzero ideals is `1/|𝓔ˣ|` times the sum over nonzero elements. -/
theorem hasSum_ideal_iff (F : Ideal 𝓔 → ℂ) (s : ℂ) :
    HasSum (fun a : {a : Ideal 𝓔 // a ≠ ⊥} => F a.1) s ↔
      HasSum (fun y : {y : 𝓔 // y ≠ 0} => F (span {y.1})) (Nat.card 𝓔ˣ * s) := by
  classical
  let := Fintype.ofFinite 𝓔ˣ
  have hcard : (Nat.card 𝓔ˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have key {t : ℂ} (h : HasSum (fun a : {a : Ideal 𝓔 // a ≠ ⊥} => F a.1) t) :
      HasSum (fun y : {y : 𝓔 // y ≠ 0} => F (span {y.1})) (Nat.card 𝓔ˣ * t) := by
    rw [← elementEquiv.hasSum_iff]
    have := hasSum_prod_fst (β := 𝓔ˣ) h
    rw [nsmul_eq_mul, ← Nat.card_eq_fintype_card] at this
    convert this using 2 with p
    rw [Function.comp_apply, span_elementEquiv]
  refine ⟨key, fun h => ?_⟩
  have hprod : Summable (fun p : {a : Ideal 𝓔 // a ≠ ⊥} × 𝓔ˣ => F p.1.1) := by
    have h' := h.summable
    rw [← elementEquiv.summable_iff] at h'
    convert h' using 2 with p
    rw [Function.comp_apply, span_elementEquiv]
  have hF : Summable (fun a : {a : Ideal 𝓔 // a ≠ ⊥} => F a.1) :=
    hprod.comp_injective (i := fun a => (a, 1)) fun x y h => (Prod.ext_iff.mp h).1
  have ht := key hF.hasSum
  rw [← mul_left_cancel₀ hcard (ht.unique h)]
  exact hF.hasSum

/-- Splitting off the zero element. -/
lemma hasSum_ne_zero_iff {G : 𝓔 → ℂ} {T : ℂ} :
    HasSum G T ↔ HasSum (fun y : {y : 𝓔 // y ≠ 0} => G y.1) (T - G 0) := by
  classical
  let e : {y : 𝓔 // y ∉ ({0} : Finset 𝓔)} ≃ {y : 𝓔 // y ≠ 0} :=
    Equiv.subtypeEquivRight fun y => Finset.notMem_singleton
  rw [show T = (T - G 0) + ∑ i ∈ ({0} : Finset 𝓔), G i by simp, ← Finset.hasSum_compl_iff,
    Finset.sum_singleton, add_sub_cancel_right]
  exact e.hasSum_iff (f := fun y : {y : 𝓔 // y ≠ 0} => G y.1)

/-! ### The untwisted formula -/

lemma twistedGauss_top (k : 𝓔) : twistedGauss (fun _ => (1 : ℂ)) ⊤ 1 k = 1 := by
  rw [twistedGauss, finsum_eq_single _ 0 fun x hx => absurd (Subsingleton.elim x 0) hx, map_one,
    div_one, ← map_mul, differentCharacter_eisEmbedding, one_mul]

lemma normSq_eisEmbedding (y : 𝓔) :
    Complex.normSq (eisEmbedding y) = (absNorm (span {y}) : ℝ) := by
  rw [← elementNorm_eq_normSq, elementNorm]

/-- The untwisted formula [(E2)](../../../docs/gl-sieve/examples.md#eq-e2) gives `Σ_a f(N a / V) = V · zeroMode f - f(0)/|𝓔ˣ| + V Σ_j 𝒯f(V N j)`. -/
theorem hasSum_ideal_poisson (f : 𝓢(ℝ, ℂ)) {V : ℝ} (hV : 0 < V) :
    HasSum (fun a : {a : Ideal 𝓔 // a ≠ ⊥} => f (absNorm a.1 / V))
      (V * zeroMode f - f 0 / Nat.card 𝓔ˣ +
        V * ∑' j : {j : Ideal 𝓔 // j ≠ ⊥}, sqTransform f (V * absNorm j.1)) := by
  have hcard : (Nat.card 𝓔ˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  obtain ⟨hsum, hpois⟩ := hasSum_twisted_poisson f hV (I := ⊤) (m := 1) (by simp) top_ne_bot
    (χ := fun _ => 1) (fun _ _ _ => rfl)
  simp only [twistedGauss_top, mul_one, map_one, normSq_eisEmbedding, div_one,
    Complex.ofReal_one] at hsum hpois
  set D := ∑' k : 𝓔, gaoZhaoTransform f √((absNorm (span {k}) : ℝ) * V) with hD
  have hdual := (hasSum_ne_zero_iff.mp hsum.hasSum)
  simp only [span_singleton_eq_bot.mpr rfl, absNorm_bot, Nat.cast_zero, zero_mul,
    Real.sqrt_zero] at hdual
  have hj : HasSum (fun j : {j : Ideal 𝓔 // j ≠ ⊥} => sqTransform f (V * absNorm j.1))
      ((D - gaoZhaoTransform f 0) / Nat.card 𝓔ˣ) := by
    rw [hasSum_ideal_iff (fun j => sqTransform f (V * absNorm j)), mul_div_cancel₀ _ hcard]
    convert hdual using 2 with y
    rw [sqTransform, mul_comm]
  have hprim := (hasSum_ideal_iff (fun a => f ((absNorm a : ℝ) / V))
    ((V * D - f 0) / Nat.card 𝓔ˣ)).mpr (by
      rw [mul_div_cancel₀ _ hcard]
      have := hasSum_ne_zero_iff.mp hpois
      simpa [span_singleton_eq_bot.mpr rfl] using this)
  convert hprim using 1
  rw [hj.tsum_eq, zeroMode]
  field_simp
  ring

/-! ### The twisted formula -/

/-- The Gauss sum at frequency one in the additive character of `hasSum_twisted_poisson`. -/
def rayGauss (f : Ideal 𝓔) (χ : Ideal 𝓔 →*₀ ℂ) : ℂ :=
  twistedGauss (fun y => χ (span {y})) f (generator f) 1

section Ray

variable {f : Ideal 𝓔} {χ : Ideal 𝓔 →*₀ ℂ}

lemma IsRayCharacter.apply_bot (hχ : IsRayCharacter f χ) : χ ⊥ = 0 := by
  by_contra h
  exact ((hχ.2.1 ⊥).mp h).1 rfl

lemma norm_apply_le_one_of_sq (hχ : IsRayCharacter f χ)
    (hsq : ∀ a, IsCoprime a f → χ a ^ 2 = 1) (a : Ideal 𝓔) : ‖χ a‖ ≤ 1 := by
  by_cases h : IsCoprime a f
  · have h1 : ‖χ a‖ ^ 2 = 1 := by rw [← norm_pow, hsq a h, norm_one]
    nlinarith [norm_nonneg (χ a)]
  · rw [hχ.eq_zero h, norm_zero]
    exact zero_le_one

/-- `G(k) = χ((k)) G(1)` for a real ray character: the twist is its own inverse. -/
theorem twistedGauss_ray_eq_mul (hχ : IsRayCharacter f χ) (ht : RayPrimeTests f χ)
    (hf : f ≠ ⊤) (hsq : ∀ a, IsCoprime a f → χ a ^ 2 = 1) (k : 𝓔) :
    twistedGauss (fun y => χ (span {y})) f (generator f) k = χ (span {k}) * rayGauss f χ := by
  classical
  by_cases hk : IsCoprime f (span {k})
  · let := Ring.HasFiniteQuotients.finiteQuotient hχ.1
    let := Fintype.ofFinite (𝓔 ⧸ f)
    have hu : IsUnit (Ideal.Quotient.mk f k) := (isUnit_mk_iff_coprime_span f k).mpr hk
    have h := gaussSum_mulShift (rayMulChar hχ hf) (quotientDifferentCharacter f) hu.unit
    rw [IsUnit.unit_spec, rayMulChar_mk] at h
    have hk2 : χ (span {k}) ^ 2 = 1 := hsq _ hk.symm
    rw [rayGauss, twistedGauss_ray_eq hχ hf, twistedGauss_ray_eq hχ hf, map_one,
      AddChar.mulShift_one, ← h, ← mul_assoc, ← sq, hk2, one_mul]
  · rw [twistedGauss_ray_eq_zero hχ ht hf hk, hχ.eq_zero (fun h => hk h.symm), zero_mul]

/-- The exact formula [(E3)](../../../docs/gl-sieve/examples.md#eq-e3) for a real ray character passing the prime tests, with its Gauss sum. -/
theorem hasSum_ray_poisson (W : 𝓢(ℝ, ℂ)) (hχ : IsRayCharacter f χ) (ht : RayPrimeTests f χ)
    (hf : f ≠ ⊤) (hsq : ∀ a, IsCoprime a f → χ a ^ 2 = 1) {X : ℝ} (hX : 0 < X) :
    HasSum (fun a : {a : Ideal 𝓔 // a ≠ ⊥} => χ a.1 * W (absNorm a.1 / X))
      (X / absNorm f * rayGauss f χ *
        ∑' j : {j : Ideal 𝓔 // j ≠ ⊥}, χ j.1 * sqTransform W (X * absNorm j.1 / absNorm f)) := by
  have hcard : (Nat.card 𝓔ˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hF : (0 : ℝ) < absNorm f :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hχ.1))
  have hper : ∀ y y', y - y' ∈ f → χ (span {y}) = χ (span {y'}) :=
    fun _ _ h => hχ.apply_span_eq hf h
  obtain ⟨-, hpois⟩ := hasSum_twisted_poisson W hX (span_generator f) hχ.1 hper
  simp only [normSq_eisEmbedding, span_generator, twistedGauss_ray_eq_mul hχ ht hf hsq] at hpois
  set h : 𝓔 → ℂ := fun k => χ (span {k}) *
    gaoZhaoTransform W √((absNorm (span {k}) : ℝ) * X / absNorm f) with hh
  have hsumh : Summable h := by
    obtain ⟨hs1, -⟩ := hasSum_twisted_poisson W (by positivity : 0 < X / absNorm f) (I := ⊤)
      (m := 1) (by simp) top_ne_bot (χ := fun _ => 1) (fun _ _ _ => rfl)
    simp only [twistedGauss_top, mul_one, map_one, normSq_eisEmbedding, div_one] at hs1
    refine Summable.of_norm_bounded ((summable_norm_iff (E := ℂ)).mpr hs1) fun k => ?_
    rw [hh, norm_mul, mul_div_assoc]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_apply_le_one_of_sq hχ hsq _)
  have hT : ∑' k : 𝓔, gaoZhaoTransform W √((absNorm (span {k}) : ℝ) * X / absNorm f) *
      (χ (span {k}) * rayGauss f χ) = rayGauss f χ * ∑' k, h k := by
    rw [← tsum_mul_left]
    exact tsum_congr fun k => by rw [hh]; ring
  rw [hT] at hpois
  have h0 : χ (span {(0 : 𝓔)}) = 0 := by rw [span_singleton_eq_bot.mpr rfl]; exact hχ.apply_bot
  have hj : HasSum (fun j : {j : Ideal 𝓔 // j ≠ ⊥} => χ j.1 *
      sqTransform W (X * absNorm j.1 / absNorm f)) ((∑' k, h k) / Nat.card 𝓔ˣ) := by
    rw [hasSum_ideal_iff (fun j => χ j * sqTransform W (X * absNorm j / absNorm f)),
      mul_div_cancel₀ _ hcard]
    have h00 : h 0 = 0 := by simp only [hh, h0, zero_mul]
    have := hasSum_ne_zero_iff.mp hsumh.hasSum
    rw [h00, sub_zero] at this
    convert this using 2 with y
    simp only [hh, sqTransform]
    rw [mul_comm X]
  have hprim := (hasSum_ideal_iff (fun a => χ a * W ((absNorm a : ℝ) / X))
    ((X / absNorm f * (rayGauss f χ * ∑' k, h k)) / Nat.card 𝓔ˣ)).mpr (by
      rw [mul_div_cancel₀ _ hcard]
      have := hasSum_ne_zero_iff.mp hpois
      rw [h0, mul_zero, sub_zero] at this
      convert this using 2 with y
      rw [mul_comm])
  convert hprim using 1
  rw [hj.tsum_eq]
  ring

end Ray

/-! ### The smoothed character bound -/

/-- One dyadic step: a quantity bounded by `B₀` and by `B₄ / s²` is at most a geometric sum of
the indicators `s ≤ 2^m`. -/
lemma le_dyadic_sum {s φ B₀ B₄ : ℝ} (hs : 0 < s) {M : ℕ} (hM : s ≤ 2 ^ M) (h0 : φ ≤ B₀)
    (h4 : s ^ 2 * φ ≤ B₄) (hB₄ : 0 ≤ B₄) :
    φ ≤ max B₀ (4 * B₄) *
      ∑ m ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ m * if s ≤ 2 ^ m then 1 else 0 := by
  classical
  have hex : ∃ m : ℕ, s ≤ 2 ^ m := ⟨M, hM⟩
  have hm0M : Nat.find hex ≤ M := Nat.find_min' hex hM
  have hsm : s ≤ 2 ^ Nat.find hex := Nat.find_spec hex
  have hterm : (1 / 4 : ℝ) ^ Nat.find hex ≤
      ∑ m ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ m * if s ≤ 2 ^ m then 1 else 0 := by
    have := Finset.single_le_sum (f := fun m => (1 / 4 : ℝ) ^ m * if s ≤ 2 ^ m then 1 else 0)
      (fun m _ => by split_ifs <;> positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hm0M))
    simpa [hsm] using this
  have hD : 0 ≤ max B₀ (4 * B₄) := le_max_of_le_right (by positivity)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hterm hD)
  by_cases h : Nat.find hex = 0
  · rw [h, pow_zero, mul_one]
    exact h0.trans (le_max_left _ _)
  · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h
    have hlt : (2 : ℝ) ^ j < s := not_le.mp (Nat.find_min hex (by omega))
    have h4j : (4 : ℝ) ^ j ≤ s ^ 2 := by
      rw [show (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact pow_le_pow_left₀ (by positivity) hlt.le 2
    calc φ ≤ B₄ / s ^ 2 := by rw [le_div_iff₀ (by positivity)]; linarith
      _ ≤ B₄ / 4 ^ j := div_le_div_of_nonneg_left hB₄ (by positivity) h4j
      _ = 4 * B₄ * (1 / 4) ^ (j + 1) := by rw [pow_succ, one_div_pow]; field_simp
      _ ≤ max B₀ (4 * B₄) * (1 / 4) ^ Nat.find hex := by
          rw [hj]; gcongr; exact le_max_right _ _

/-- `Σ_{k ≠ 0} |𝒯 P(w N k)| ≪_P 1 / w` for every `w > 0`, on finite sets of frequencies. -/
theorem exists_sum_norm_transform_le (P : 𝓢(ℝ, ℂ)) :
    ∃ C ≥ (0 : ℝ), ∀ w : ℝ, 0 < w → ∀ S : Finset 𝓔, (∀ k ∈ S, k ≠ 0) →
      ∑ k ∈ S, ‖gaoZhaoTransform P √((absNorm (span {k}) : ℝ) * w)‖ ≤ C / w := by
  classical
  obtain ⟨A, hA0, hA⟩ := exists_card_elementRows_le
  obtain ⟨B₀, hB₀⟩ := exists_pow_mul_norm_gaoZhaoTransform_le P 0
  obtain ⟨B₄, hB₄⟩ := exists_pow_mul_norm_gaoZhaoTransform_le P 4
  have hB₄0 : 0 ≤ B₄ := (by positivity : (0 : ℝ) ≤ 0 ^ 4 * ‖gaoZhaoTransform P 0‖).trans
    (hB₄ 0 le_rfl)
  set D := max B₀ (4 * B₄)
  have hD : 0 ≤ D := le_max_of_le_right (by positivity)
  refine ⟨2 * D * A, by positivity, fun w hw S hS => ?_⟩
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt
    (∑ k ∈ S, (absNorm (span {k}) : ℝ) * w) (by norm_num : (1 : ℝ) < 2)
  set ind : ℕ → 𝓔 → ℝ := fun m k => if (absNorm (span {k}) : ℝ) * w ≤ 2 ^ m then 1 else 0
  have hpt : ∀ k ∈ S, ‖gaoZhaoTransform P √((absNorm (span {k}) : ℝ) * w)‖ ≤
      D * ∑ m ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ m * ind m k := fun k hk => by
    have hn : (1 : ℝ) ≤ absNorm (span {k}) := one_le_elementNorm (hS k hk)
    have hs : 0 < (absNorm (span {k}) : ℝ) * w := by positivity
    have hsq : √((absNorm (span {k}) : ℝ) * w) ^ 2 = (absNorm (span {k}) : ℝ) * w :=
      Real.sq_sqrt hs.le
    refine le_dyadic_sum hs ?_ ?_ ?_ hB₄0
    · exact (Finset.single_le_sum (f := fun k => (absNorm (span {k}) : ℝ) * w)
        (fun k _ => by positivity) hk).trans hM.le
    · have := hB₀ _ (Real.sqrt_nonneg ((absNorm (span {k}) : ℝ) * w))
      rwa [pow_zero, one_mul] at this
    · have := hB₄ _ (Real.sqrt_nonneg ((absNorm (span {k}) : ℝ) * w))
      rwa [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hsq] at this
  have hcount : ∀ m : ℕ, ∑ k ∈ S, ind m k ≤ A * (2 ^ m / w) := fun m => by
    simp only [ind]
    rw [Finset.sum_boole]
    by_cases hR : 1 ≤ 2 ^ m / w
    · refine le_trans ?_ (hA _ hR)
      exact_mod_cast Finset.card_le_card fun k hk => by
        obtain ⟨hkS, hkn⟩ := Finset.mem_filter.mp hk
        exact (mem_elementRows (by positivity)).mpr ⟨hS k hkS, by rwa [le_div_iff₀ hw]⟩
    · have : S.filter (fun k => (absNorm (span {k}) : ℝ) * w ≤ 2 ^ m) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun k hk hkn => hR (by
          rw [le_div_iff₀ hw]
          have : (1 : ℝ) ≤ absNorm (span {k}) := one_le_elementNorm (hS k hk)
          nlinarith)
      rw [this, Finset.card_empty, Nat.cast_zero]
      positivity
  have hgeom : ∀ m : ℕ, (1 / 4 : ℝ) ^ m * (A * (2 ^ m / w)) = A / w * (1 / 2) ^ m := by
    intro m
    rw [show (1 / 4 : ℝ) = 1 / 2 * (1 / 2) by norm_num, mul_pow, one_div_pow]
    field_simp
  calc ∑ k ∈ S, ‖gaoZhaoTransform P √((absNorm (span {k}) : ℝ) * w)‖
      ≤ ∑ k ∈ S, D * ∑ m ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ m * ind m k :=
        Finset.sum_le_sum hpt
    _ = D * ∑ m ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ m * ∑ k ∈ S, ind m k := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ D * ∑ m ∈ Finset.range (M + 1), (1 / 4 : ℝ) ^ m * (A * (2 ^ m / w)) := by
        gcongr with m
        exact hcount m
    _ = D * (A / w) * ∑ m ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ m := by
        rw [Finset.sum_congr rfl fun m _ => hgeom m, ← Finset.mul_sum, mul_assoc]
    _ ≤ D * (A / w) * 2 := by gcongr; exact sum_geometric_two_le _
    _ = 2 * D * A / w := by ring

/-- The bound in [§4, (7)](../../../docs/gl-sieve/report.md#eq-7), uniformly in `X > 0`, for any Schwartz weight. -/
theorem exists_norm_ray_sum_le (W : 𝓢(ℝ, ℂ)) :
    ∃ C ≥ (0 : ℝ), ∀ (f : Ideal 𝓔) (χ : Ideal 𝓔 →*₀ ℂ), IsRayCharacter f χ →
      RayPrimeTests f χ → f ≠ ⊤ → (∀ a, IsCoprime a f → χ a ^ 2 = 1) → ∀ X : ℝ, 0 < X →
        ‖∑' a : {a : Ideal 𝓔 // a ≠ ⊥}, χ a.1 * W (absNorm a.1 / X)‖ ≤ C * √(absNorm f : ℝ) := by
  classical
  obtain ⟨C, hC, hS⟩ := exists_sum_norm_transform_le W
  refine ⟨C, hC, fun f χ hχ ht hf hsq X hX => ?_⟩
  have hcard : (Nat.card 𝓔ˣ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  have hF : (0 : ℝ) < absNorm f :=
    Nat.cast_pos.mpr (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hχ.1))
  have hw : 0 < X / absNorm f := by positivity
  have hper : ∀ y y', y - y' ∈ f → χ (span {y}) = χ (span {y'}) :=
    fun _ _ h => hχ.apply_span_eq hf h
  obtain ⟨hs, hpois⟩ := hasSum_twisted_poisson W hX (span_generator f) hχ.1 hper
  simp only [normSq_eisEmbedding, span_generator] at hs hpois
  set G := fun k => twistedGauss (fun y => χ (span {y})) f (generator f) k with hG
  set T := fun k : 𝓔 => gaoZhaoTransform W √((absNorm (span {k}) : ℝ) * X / absNorm f)
    with hT
  have hTw : ∀ k : 𝓔, T k = gaoZhaoTransform W √((absNorm (span {k}) : ℝ) * (X / absNorm f)) :=
    fun k => by simp only [hT, mul_div_assoc]
  have h0 : χ (span {(0 : 𝓔)}) = 0 := by rw [span_singleton_eq_bot.mpr rfl]; exact hχ.apply_bot
  have hG0 : G 0 = 0 := by
    show twistedGauss (fun y => χ (span {y})) f (generator f) 0 = 0
    rw [twistedGauss_ray_eq_mul hχ ht hf hsq, h0, zero_mul]
  have hfin : ∀ S : Finset 𝓔, ∑ k ∈ S, ‖T k * G k‖ ≤ C / (X / absNorm f) * √(absNorm f : ℝ) := by
    intro S
    calc ∑ k ∈ S, ‖T k * G k‖ = ∑ k ∈ S.erase 0, ‖T k * G k‖ := by
          refine (Finset.sum_erase _ ?_).symm
          rw [hG0, mul_zero, norm_zero]
      _ ≤ ∑ k ∈ S.erase 0, ‖T k‖ * √(absNorm f : ℝ) := Finset.sum_le_sum fun k _ => by
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (norm_twistedGauss_ray_le hχ ht hf k) (norm_nonneg _)
      _ ≤ C / (X / absNorm f) * √(absNorm f : ℝ) := by
          rw [← Finset.sum_mul]
          gcongr
          simp only [hTw]
          exact hS _ hw _ fun k hk => Finset.ne_of_mem_erase hk
  have hsn : Summable fun k => ‖T k * G k‖ := (summable_norm_iff (E := ℂ)).mpr hs
  have hdual : ‖∑' k, T k * G k‖ ≤ C / (X / absNorm f) * √(absNorm f : ℝ) :=
    (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_of_sum_le hfin)
  set s := (X : ℂ) / (absNorm f : ℝ) * ∑' k, T k * G k with hsdef
  have hel : HasSum (fun y : {y : 𝓔 // y ≠ 0} => χ (span {y.1}) * W (absNorm (span {y.1}) / X))
      s := by
    have := hasSum_ne_zero_iff.mp hpois
    rw [h0, mul_zero, sub_zero] at this
    convert this using 2 with y
    rw [mul_comm]
  have hid := (hasSum_ideal_iff (fun a => χ a * W ((absNorm a : ℝ) / X)) (s / Nat.card 𝓔ˣ)).mpr
    (by rw [mul_div_cancel₀ _ hcard]; exact hel)
  rw [hid.tsum_eq, norm_div, Complex.norm_natCast]
  have h1 : (1 : ℝ) ≤ Nat.card 𝓔ˣ := by exact_mod_cast Nat.card_pos
  calc ‖s‖ / Nat.card 𝓔ˣ ≤ ‖s‖ := div_le_self (norm_nonneg _) h1
    _ = X / absNorm f * ‖∑' k, T k * G k‖ := by
        rw [hsdef, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hX.le, Real.norm_of_nonneg hF.le]
    _ ≤ X / absNorm f * (C / (X / absNorm f) * √(absNorm f : ℝ)) := by gcongr
    _ = C * √(absNorm f : ℝ) := by field_simp

end Masullo.QRH.MeanSquare
