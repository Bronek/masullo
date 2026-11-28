import Masullo.QRH.MeanSquare.FamilyCharacter
import Masullo.QRH.MeanSquare.FirstPoisson
import Masullo.QRH.MeanSquare.GaussNorm
import Masullo.QRH.MeanSquare.Transfer

/-!
# Smoothed sums of primitive ray characters

For a ray character `χ` modulo `f ≠ 1` that passes a prime test at every prime of `f`, the
twisted Gauss sums of `y ↦ χ((y))` have norm at most `√N f` and vanish at frequencies sharing
a prime with `f` (`norm_twistedGauss_ray_le`). With a weight `P` whose radial transform
vanishes outside `(-1, 1)`, Poisson summation then gives
`|∑_y P(N y / X) χ((y))| ≤ C √N f` uniformly in `X > 0` (`exists_norm_tsum_ray_le`). This is
the bound form of (5) in the corrected Lemma 7.2 (`gl-note/repair/lemma72-corrected.md`, §2),
used for the initial estimate of Goldmakher–Louvel, §4. The trivial character gives
`∑_y P(N y / X) = O(X)` for `X ≥ 1` (`exists_norm_tsum_le_of_band`).
-/

noncomputable section

open NumberField Ideal
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

/-! ### Ray characters as characters of the residue ring -/

section Ray

variable {f : Ideal 𝓔} {χ : Ideal 𝓔 →*₀ ℂ}

lemma IsRayCharacter.eq_zero (hχ : IsRayCharacter f χ) {a : Ideal 𝓔} (h : ¬ IsCoprime a f) :
    χ a = 0 := by
  by_contra h0
  exact h ((hχ.2.1 a).mp h0).2

private lemma ne_zero_of_sub_one_mem (hf : f ≠ ⊤) {t : 𝓔} (ht : t - 1 ∈ f) : t ≠ 0 := by
  rintro rfl
  apply hf
  rw [eq_top_iff_one]
  simpa using f.neg_mem ht

/-- The values `χ((x))` depend only on `x` modulo `f`. -/
lemma IsRayCharacter.apply_span_eq (hχ : IsRayCharacter f χ) (hf : f ≠ ⊤) {x y : 𝓔}
    (h : x - y ∈ f) : χ (span {x}) = χ (span {y}) := by
  have hxy : Ideal.Quotient.mk f x = Ideal.Quotient.mk f y := Ideal.Quotient.eq.mpr h
  by_cases hx : IsCoprime f (span {x})
  · have hu : IsUnit (Ideal.Quotient.mk f x) := (isUnit_mk_iff_coprime_span f x).mpr hx
    obtain ⟨v, hv⟩ := hu.exists_right_inv
    obtain ⟨y', rfl⟩ := Ideal.Quotient.mk_surjective v
    have h1 : x * y' - 1 ∈ f := Ideal.Quotient.eq.mp (by rw [map_mul, hv, map_one])
    have h2 : y * y' - 1 ∈ f := Ideal.Quotient.eq.mp (by rw [map_mul, ← hxy, hv, map_one])
    have e1 := hχ.2.2 _ (ne_zero_of_sub_one_mem hf h1) h1
    have e2 := hχ.2.2 _ (ne_zero_of_sub_one_mem hf h2) h2
    rw [← span_singleton_mul_span_singleton, map_mul] at e1 e2
    have hy' : χ (span {y'}) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at e1
      exact zero_ne_one e1
    exact mul_right_cancel₀ hy' (e1.trans e2.symm)
  · have hy : ¬ IsCoprime f (span {y}) := by
      rwa [← isUnit_mk_iff_coprime_span, ← hxy, isUnit_mk_iff_coprime_span]
    rw [hχ.eq_zero (fun h' => hx h'.symm), hχ.eq_zero (fun h' => hy h'.symm)]

/-- A ray character modulo `f ≠ 1` as a multiplicative character of `𝓔 ⧸ f`. -/
def rayMulChar (hχ : IsRayCharacter f χ) (hf : f ≠ ⊤) : MulChar (𝓔 ⧸ f) ℂ where
  toFun r := χ (span {Quotient.out r})
  map_one' := by
    rw [hχ.apply_span_eq hf (y := 1) (by
      rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out, map_one]), span_singleton_one,
      ← one_eq_top, map_one]
  map_mul' r s := by
    rw [hχ.apply_span_eq hf (y := Quotient.out r * Quotient.out s) (by
      rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out, map_mul, Ideal.Quotient.mk_out,
        Ideal.Quotient.mk_out]), ← span_singleton_mul_span_singleton, map_mul]
  map_nonunit' r hr := by
    apply hχ.eq_zero
    intro h
    apply hr
    rw [← Ideal.Quotient.mk_out r]
    exact (isUnit_mk_iff_coprime_span f _).mpr h.symm

lemma rayMulChar_mk (hχ : IsRayCharacter f χ) (hf : f ≠ ⊤) (x : 𝓔) :
    rayMulChar hχ hf (Ideal.Quotient.mk f x) = χ (span {x}) :=
  hχ.apply_span_eq hf (by rw [← Ideal.Quotient.eq, Ideal.Quotient.mk_out])

lemma twistedGauss_ray_eq (hχ : IsRayCharacter f χ) (hf : f ≠ ⊤) [Fintype (𝓔 ⧸ f)] (k : 𝓔) :
    twistedGauss (fun y => χ (span {y})) f (generator f) k =
      gaussSum (rayMulChar hχ hf)
        ((quotientDifferentCharacter f).mulShift (Ideal.Quotient.mk f k)) := by
  rw [twistedGauss, finsum_eq_sum_of_fintype, gaussSum]
  refine Finset.sum_congr rfl fun x _ => ?_
  change _ = χ (span {Quotient.out x}) * _
  conv_rhs => rw [AddChar.mulShift_apply, ← Ideal.Quotient.mk_out x, ← map_mul,
    quotientDifferentCharacter_mk, Ideal.Quotient.mk_out, map_mul]

/-- The prime tests that make a ray character primitive. -/
def RayPrimeTests (f : Ideal 𝓔) (χ : Ideal 𝓔 →*₀ ℂ) : Prop :=
  ∀ P m : Ideal 𝓔, Prime P → f = P * m →
    ∃ x : 𝓔, IsCoprime (span {x}) f ∧ x - 1 ∈ m ∧ χ (span {x}) ≠ 1

/-- At a frequency sharing a prime with `f` the twisted Gauss sum vanishes. -/
theorem twistedGauss_ray_eq_zero (hχ : IsRayCharacter f χ) (ht : RayPrimeTests f χ)
    (hf : f ≠ ⊤) {k : 𝓔} (hk : ¬ IsCoprime f (span {k})) :
    twistedGauss (fun y => χ (span {y})) f (generator f) k = 0 := by
  classical
  let := Ring.HasFiniteQuotients.finiteQuotient hχ.1
  let := Fintype.ofFinite (𝓔 ⧸ f)
  obtain ⟨P, hm, hle⟩ := exists_le_maximal _ (mt isCoprime_iff_sup_eq.mpr hk)
  have hP0 : P ≠ ⊥ := fun h => hχ.1 (eq_bot_iff.mpr (h ▸ le_sup_left.trans hle))
  have hP : Prime P := (Ideal.prime_iff_isPrime hP0).mpr hm.isPrime
  obtain ⟨m, hfm⟩ : P ∣ f := dvd_iff_le.mpr (le_sup_left.trans hle)
  have hkP : k ∈ P := (span_singleton_le_iff_mem _).mp (le_sup_right.trans hle)
  obtain ⟨x, hxc, hx1, hx⟩ := ht P m hP hfm
  have hu : IsUnit (Ideal.Quotient.mk f x) := (isUnit_mk_iff_coprime_span f x).mpr hxc.symm
  have hfix : Ideal.Quotient.mk f k * hu.unit = Ideal.Quotient.mk f k := by
    rw [IsUnit.unit_spec, ← map_mul, Ideal.Quotient.eq,
      show k * x - k = k * (x - 1) by ring, hfm]
    exact Ideal.mul_mem_mul hkP hx1
  have h := gaussSum_mulShift (rayMulChar hχ hf)
    ((quotientDifferentCharacter f).mulShift (Ideal.Quotient.mk f k)) hu.unit
  rw [AddChar.mulShift_mulShift, hfix, IsUnit.unit_spec, rayMulChar_mk] at h
  rw [twistedGauss_ray_eq hχ hf]
  have h' : (χ (span {x}) - 1) * gaussSum (rayMulChar hχ hf)
      ((quotientDifferentCharacter f).mulShift (Ideal.Quotient.mk f k)) = 0 := by
    rw [sub_mul, h, one_mul, sub_self]
  exact (mul_eq_zero.mp h').resolve_left (sub_ne_zero.mpr hx)

/-- The twisted Gauss sums of a ray character passing the prime tests have norm at most
`√N f`. -/
theorem norm_twistedGauss_ray_le (hχ : IsRayCharacter f χ) (ht : RayPrimeTests f χ)
    (hf : f ≠ ⊤) (k : 𝓔) :
    ‖twistedGauss (fun y => χ (span {y})) f (generator f) k‖ ≤ √(absNorm f : ℝ) := by
  classical
  by_cases hk : IsCoprime f (span {k})
  · let := Ring.HasFiniteQuotients.finiteQuotient hχ.1
    let := Fintype.ofFinite (𝓔 ⧸ f)
    have hu : IsUnit (Ideal.Quotient.mk f k) := (isUnit_mk_iff_coprime_span f k).mpr hk
    have h := gaussSum_mulShift (rayMulChar hχ hf) (quotientDifferentCharacter f) hu.unit
    rw [IsUnit.unit_spec] at h
    have hn : ‖rayMulChar hχ hf hu.unit‖ = 1 :=
      Complex.norm_eq_one_of_mem_rootsOfUnity ((rayMulChar hχ hf).apply_mem_rootsOfUnity _)
    rw [IsUnit.unit_spec] at hn
    have hb := norm_gaussSum_le_sqrt_card (rayMulChar hχ hf)
      (quotientDifferentCharacter_isPrimitive hχ.1)
    rw [← Nat.card_eq_fintype_card, ← Ideal.absNorm_eq_natCard, ← h, norm_mul, hn,
      one_mul] at hb
    rwa [twistedGauss_ray_eq hχ hf]
  · rw [twistedGauss_ray_eq_zero hχ ht hf hk, norm_zero]
    positivity

end Ray

/-! ### Poisson summation with a band-limited weight -/

private lemma normSq_generator' (e : Ideal 𝓔) :
    Complex.normSq (eisEmbedding (generator e)) = absNorm e := by
  rw [Complex.normSq_eq_norm_sq, norm_eisEmbedding_generator, Real.sq_sqrt (Nat.cast_nonneg _)]

lemma one_le_elementNorm {k : 𝓔} (hk : k ≠ 0) : (1 : ℝ) ≤ elementNorm k := by
  have : elementNorm k ≠ 0 := by
    unfold elementNorm
    exact absNorm_eq_zero_iff.not.mpr (by simpa using hk)
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

lemma norm_differentCharacter (z : ℂ) : ‖differentCharacter z‖ = 1 := by
  rw [differentCharacter, Complex.norm_exp]
  simp

/-- The trivial bound `#(𝓔 ⧸ I)` for a twisted Gauss sum of a function bounded by one. -/
lemma norm_twistedGauss_le_absNorm {χ : 𝓔 → ℂ} (hχ : ∀ y, ‖χ y‖ ≤ 1) {I : Ideal 𝓔}
    (hI : I ≠ ⊥) (m k : 𝓔) : ‖twistedGauss χ I m k‖ ≤ absNorm I := by
  classical
  let := Ring.HasFiniteQuotients.finiteQuotient hI
  let := Fintype.ofFinite (𝓔 ⧸ I)
  rw [twistedGauss, finsum_eq_sum_of_fintype]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ x : 𝓔 ⧸ I, ‖χ (Quotient.out x) * differentCharacter
        (eisEmbedding k * eisEmbedding (Quotient.out x) / eisEmbedding m)‖
      ≤ ∑ _x : 𝓔 ⧸ I, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
        rw [norm_mul, norm_differentCharacter, mul_one]; exact hχ _
    _ = absNorm I := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card,
          ← Ideal.absNorm_eq_natCard]

/-- A Schwartz weight whose radial transform in Gao–Zhao's coordinates vanishes outside
`(-1, 1)`, such as the majorant of `exists_transferMajorant`. -/
def IsBandLimited (P : 𝓢(ℝ, ℂ)) : Prop := ∀ t, 1 ≤ |t| → gaoZhaoTransform P t = 0

private lemma transform_eq_zero {P : 𝓢(ℝ, ℂ)} (hP : IsBandLimited P) {r : ℝ} (hr : 1 ≤ r) :
    gaoZhaoTransform P (√r) = 0 :=
  hP _ (by rw [abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.one_le_sqrt.mpr hr)

/-- Bound form of the smoothed Poisson formula (5) of the corrected Lemma 7.2: for a ray
character modulo `f ≠ 1` passing the prime tests, `|∑_y P(N y / X) χ((y))| ≤ C √N f` for
every `X > 0`. The dual sum has no zero frequency and only `O(N f / X)` nonzero frequencies,
each with Gauss sum of norm at most `√N f`. -/
theorem exists_norm_tsum_ray_le {P : 𝓢(ℝ, ℂ)} (hP : IsBandLimited P) :
    ∃ C ≥ (0 : ℝ), ∀ (f : Ideal 𝓔) (χ : Ideal 𝓔 →*₀ ℂ), IsRayCharacter f χ →
      RayPrimeTests f χ → f ≠ ⊤ → ∀ X : ℝ, 0 < X →
        Summable (fun y : 𝓔 => P (elementNorm y / X) * χ (span {y})) ∧
        ‖∑' y : 𝓔, P (elementNorm y / X) * χ (span {y})‖ ≤ C * √(absNorm f : ℝ) := by
  classical
  obtain ⟨A, hA0, hA⟩ := exists_card_elementRows_le
  obtain ⟨B, hB⟩ := exists_pow_mul_norm_gaoZhaoTransform_le P 0
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (by simpa using hB 0 le_rfl)
  refine ⟨A * B, by positivity, fun f χ hχ ht hf X hX => ?_⟩
  have hper : ∀ y y', y - y' ∈ f → χ (span {y}) = χ (span {y'}) :=
    fun _ _ h => hχ.apply_span_eq hf h
  obtain ⟨-, hpois⟩ := hasSum_twisted_poisson P hX (span_generator f) hχ.1 hper
  simp only [← elementNorm_eq_normSq] at hpois
  refine ⟨hpois.summable, ?_⟩
  rw [hpois.tsum_eq]
  have hgen : (elementNorm (generator f) : ℝ) = absNorm f := by
    rw [elementNorm, span_generator]
  rw [hgen]
  set F : ℝ := (absNorm f : ℝ)
  have hF : 0 < F := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hχ.1))
  set G := fun k => twistedGauss (fun y => χ (span {y})) f (generator f) k with hG
  set S := elementRows (F / X)
  have hzero : ∀ k ∉ S, gaoZhaoTransform P √(↑(elementNorm k) * X / F) * G k = 0 := by
    intro k hk
    by_cases hk0 : k = 0
    · have h0 : ¬ IsCoprime f (span {k}) := by
        rw [hk0, span_singleton_eq_bot.mpr rfl, isCoprime_iff_sup_eq, sup_bot_eq]
        exact hf
      simp only [G]
      rw [twistedGauss_ray_eq_zero hχ ht hf h0, mul_zero]
    · have hlt : F / X < elementNorm k := by
        by_contra h
        exact hk ((mem_elementRows (by positivity)).mpr ⟨hk0, not_lt.mp h⟩)
      rw [transform_eq_zero hP, zero_mul]
      rw [le_div_iff₀ hF, one_mul]
      rw [div_lt_iff₀ hX] at hlt
      linarith
  rw [tsum_eq_sum hzero]
  have hcard : (S.card : ℝ) ≤ A * (F / X) := by
    rcases le_or_gt 1 (F / X) with h | h
    · exact hA _ h
    · have : S = ∅ := Finset.eq_empty_of_forall_notMem fun k hk => by
        obtain ⟨hk0, hkn⟩ := (mem_elementRows (by positivity)).mp hk
        linarith [one_le_elementNorm hk0]
      rw [this, Finset.card_empty, Nat.cast_zero]
      positivity
  have hterm : ∀ k ∈ S, ‖gaoZhaoTransform P √(↑(elementNorm k) * X / F) * G k‖ ≤ B * √F :=
    fun k _ => by
      rw [norm_mul]
      exact mul_le_mul (by simpa using hB _ (Real.sqrt_nonneg _))
        (norm_twistedGauss_ray_le hχ ht hf k) (norm_nonneg _) hB0
  calc _ = X / F * ‖∑ k ∈ S, gaoZhaoTransform P √(↑(elementNorm k) * X / F) * G k‖ := by
        rw [norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hX.le,
          Real.norm_of_nonneg hF.le]
    _ ≤ X / F * (S.card * (B * √F)) := by
        gcongr
        exact (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans_eq
          (by rw [Finset.sum_const, nsmul_eq_mul]))
    _ ≤ X / F * (A * (F / X) * (B * √F)) := by gcongr
    _ = A * B * √F := by field_simp

/-- The trivial character: `|∑_y P(N y / X)| ≤ C X` for `X ≥ 1`, since only the zero frequency
survives in the dual sum. -/
theorem exists_norm_tsum_le_of_band {P : 𝓢(ℝ, ℂ)} (hP : IsBandLimited P) :
    ∃ C ≥ (0 : ℝ), ∀ X : ℝ, 1 ≤ X →
      Summable (fun y : 𝓔 => P (elementNorm y / X)) ∧
      ‖∑' y : 𝓔, P (elementNorm y / X)‖ ≤ C * X := by
  classical
  obtain ⟨B, hB⟩ := exists_pow_mul_norm_gaoZhaoTransform_le P 0
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (by simpa using hB 0 le_rfl)
  refine ⟨B, hB0, fun X hX => ?_⟩
  have hX0 : 0 < X := by linarith
  obtain ⟨-, hpois⟩ := hasSum_twisted_poisson P hX0 (m := 1) (I := ⊤) span_singleton_one
    top_ne_bot (χ := fun _ => 1) (fun _ _ _ => rfl)
  simp only [← elementNorm_eq_normSq, mul_one] at hpois
  have h1 : (elementNorm (1 : 𝓔) : ℝ) = 1 := by
    rw [elementNorm, span_singleton_one, absNorm_top, Nat.cast_one]
  rw [h1] at hpois
  refine ⟨hpois.summable, ?_⟩
  rw [hpois.tsum_eq, tsum_eq_single 0 fun k hk => by
    rw [transform_eq_zero hP, zero_mul]
    rw [div_one]
    nlinarith [one_le_elementNorm hk]]
  rw [norm_mul, norm_mul, Complex.norm_div, Complex.norm_real, Complex.ofReal_one, norm_one,
    div_one, Real.norm_of_nonneg hX0.le, mul_comm B X]
  gcongr
  have hG := norm_twistedGauss_le_absNorm (χ := fun _ => (1 : ℂ)) (fun _ => norm_one.le)
    top_ne_bot (1 : 𝓔) 0
  rw [absNorm_top, Nat.cast_one] at hG
  have hB' := hB (√(↑(elementNorm (0 : 𝓔)) * X / 1)) (Real.sqrt_nonneg _)
  rw [pow_zero, one_mul] at hB'
  calc _ ≤ B * 1 := mul_le_mul hB' hG (norm_nonneg _) hB0
    _ = B := mul_one B

end Masullo.QRH.MeanSquare
