import Masullo.QRH.MeanSquare.Family
import Masullo.QRH.MeanSquare.ReflectionTwist
import Masullo.QRH.MeanSquare.SievePoissonExact

/-!
# The character of a reduced pair

For coprime starred columns `b, c` of one class, the Eisenstein formula following
[(E1)](../../../docs/gl-sieve/examples.md#eq-e1) identifies the product of the two quadratic residue characters with the primitive character
`Ψ = χ_{bc}` of conductor `b c` (`quadraticConductor_pair`, `pairCharacter_span`), and its
Gauss sum in the normalisation of [(E3)](../../../docs/gl-sieve/examples.md#eq-e3) is `√N(bc)` (`rayGauss_pair`): the generator of `b c` is
a square unit modulo four, so the root number is `+1`.
-/

noncomputable section

open NumberField Ideal

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

/-- The reduced pair: coprime starred columns of one canonical class. -/
structure IsReducedPair (b c : Ideal 𝓔) : Prop where
  left : Starred b
  right : Starred c
  coprime : IsCoprime b c
  sameClass : familyClass b = familyClass c

namespace IsReducedPair

variable {b c : Ideal 𝓔}

lemma starred (h : IsReducedPair b c) : Starred (b * c) :=
  ⟨h.left.1.mul h.right.1, squarefree_mul_iff.mpr ⟨h.coprime.isRelPrime, h.left.2, h.right.2⟩⟩

lemma sextic_neg_one (quad : DeloupTuraevTheorem1) (h : IsReducedPair b c) :
    sextic (b * c) (-1) ^ 3 = 1 := by
  have hε := sextic_neg_one_cube_eq_of_familyClass_eq quad h.left h.right h.sameClass
  rw [← quadraticResidue_apply h.starred.1, quadraticResidue_den_mul h.left.1 h.right.1,
    quadraticResidue_apply, quadraticResidue_apply, hε, ← sq,
    ← quadraticResidue_apply h.right.1, ← map_pow]
  norm_num

end IsReducedPair

theorem quadraticConductor_pair (quad : DeloupTuraevTheorem1) {b c : Ideal 𝓔}
    (h : IsReducedPair b c) : quadraticConductor (b * c) = b * c := by
  rw [quadraticConductor, ite_eq_left (h.sextic_neg_one quad)]

/-- The Eisenstein evaluation following [(E1)](../../../docs/gl-sieve/examples.md#eq-e1) gives `Ψ((y)) = Q_b(y) Q_c(y)` for every `y ≠ 0`, including `y` meeting `6`. -/
theorem pairCharacter_span (quad : DeloupTuraevTheorem1) {b c : Ideal 𝓔} (h : IsReducedPair b c)
    {y : 𝓔} (hy : y ≠ 0) :
    eisensteinQuadraticCharacter (b * c) (span {y}) =
      quadraticResidue h.left.1 y * quadraticResidue h.right.1 y := by
  rw [eisensteinQuadraticCharacter_of_good h.starred.1, quadraticIdealCharacter,
    idealCharacterOfElement_span _ _ hy, correctedQuadratic, ite_eq_left (h.sextic_neg_one quad),
    quadraticResidue_den_mul]

/-- `Ψ((y)) = (y / b c)₂` for every `y`, the value at zero included when `b c ≠ 1`. -/
lemma pairCharacter_span_eq (quad : DeloupTuraevTheorem1) {b c : Ideal 𝓔} (h : IsReducedPair b c)
    (hbc : b * c ≠ ⊤) (y : 𝓔) :
    eisensteinQuadraticCharacter (b * c) (span {y}) = quadraticResidue h.starred.1 y := by
  by_cases hy : y = 0
  · subst hy
    rw [span_singleton_eq_bot.mpr rfl, ← zero_eq_bot, map_zero, eq_comm]
    by_contra hne
    have hc := (quadraticResidue_ne_zero h.starred.1).mp hne
    rw [span_singleton_eq_bot.mpr rfl, isCoprime_iff_sup_eq, sup_bot_eq] at hc
    exact hbc hc
  · rw [pairCharacter_span quad h hy, quadraticResidue_den_mul]

/-- The ray value at one is one. -/
lemma quadraticRayValue_one (quad : DeloupTuraevTheorem1) :
    DeloupTuraev.quadraticRayValue 1 = 1 := by
  have h := DeloupTuraev.quadraticRayValue_mk quad (n := ⊤) top_ne_bot
  rw [← one_eq_top, generator_one, map_one] at h
  have : Subsingleton (𝓔 ⧸ (1 : Ideal 𝓔)) := Ideal.Quotient.subsingleton_iff.mpr one_eq_top
  rw [h, DeloupTuraev.quadraticExponentialSum, finsum_eq_single _ 0
    fun x hx => absurd (Subsingleton.elim x 0) hx]
  simp

/-- Root number `+1`: the Gauss sum of `Ψ` in the normalisation of [(E3)](../../../docs/gl-sieve/examples.md#eq-e3) is `√N(bc)`. -/
theorem rayGauss_pair (quad : DeloupTuraevTheorem1) {b c : Ideal 𝓔} (h : IsReducedPair b c)
    (hbc : b * c ≠ ⊤) :
    rayGauss (b * c) (eisensteinQuadraticCharacter (b * c)) = √(absNorm (b * c) : ℝ) := by
  have hn := h.starred
  have hsum : rayGauss (b * c) (eisensteinQuadraticCharacter (b * c)) =
      √(absNorm (b * c) : ℝ) * normalizedGauss (b * c) 3 := by
    have hN : (√(absNorm (b * c) : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero, Real.sqrt_ne_zero']
      exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hn.1.1))
    rw [normalizedGauss, mul_div_cancel₀ _ hN, rayGauss, twistedGauss]
    refine finsum_congr fun x => ?_
    rw [pairCharacter_span_eq quad h hbc, quadraticResidue_apply, map_one, one_mul]
    rfl
  have hclass : Ideal.Quotient.mk (span {(4 : 𝓔)}) (generator (b * c)) =
      1 * ((familyClass b : QuadraticFamilyClass) : 𝓔 ⧸ span {(4 : 𝓔)}) ^ 2 := by
    rw [generator_mul h.left.1.coprime_three h.right.1.coprime_three, map_mul,
      ← familyClass_val h.left.1, ← familyClass_val h.right.1, ← h.sameClass, one_mul, sq]
  rw [hsum, normalizedGauss_three_eq_quadraticExponentialSum hn,
    ← DeloupTuraev.quadraticRayValue_mk quad hn.1.1, hclass, ReflectionTwist.ray_square quad,
    quadraticRayValue_one quad, mul_one]

end Masullo.QRH.MeanSquare
