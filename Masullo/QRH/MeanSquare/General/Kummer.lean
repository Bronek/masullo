import Masullo.QRH.MeanSquare.General.LocalValues
import Masullo.QRH.MeanSquare.General.SquareClasses

/-! # Local square classes and conductors of Kummer products -/

noncomputable section

open Ideal NumberField IsDedekindDomain HeightOneSpectrum

namespace Masullo.QRH.MeanSquare.General

variable {K : Type} [Field K] [NumberField K]
local notation "𝓘" => Ideal (𝓞 K)
local notation "𝓟" => HeightOneSpectrum (𝓞 K)
local notation "F" v => adicCompletion K v
local notation "Cl" v => Units.ModPow (F v) 2

/-- Local square class of the product of the chosen prime parameters. -/
def kummerClass (x : 𝓘 → Kˣ) (b : 𝓘) (v : 𝓟) : Cl v :=
  (Units.map (algebraMap K (F v)).toMonoidHom (kummerParameter x b) : (F v)ˣ)

lemma kummerClass_mul (x : 𝓘 → Kˣ) {b c : 𝓘} (hb : b ≠ 0) (hc : c ≠ 0) (v : 𝓟) :
    kummerClass x (b*c) v = kummerClass x b v * kummerClass x c v := by
  simp [kummerClass, kummerParameter_mul x hb hc, QuotientGroup.mk_mul]

/-- The filtration starts with all local units at level zero. At positive level
`n` it consists of those congruent to one modulo the `n`th power of the maximal ideal. -/
def localConductorExponent (v : 𝓟) (χ : (F v)ˣ →* ℤˣ) : ℕ :=
  sInf {n | ∀ u ∈ (v.adicCompletionIntegers K).units,
    (∃ z : v.adicCompletionIntegers K, (z : F v) = (u : F v)-1 ∧
      z ∈ (IsLocalRing.maximalIdeal (v.adicCompletionIntegers K))^n) → χ u = 1}

lemma localConductorExponent_one (v : 𝓟) : localConductorExponent v 1 = 0 := by
  apply Nat.eq_zero_of_le_zero
  exact Nat.sInf_le (show (0:ℕ) ∈ _ from fun _ _ _ => rfl)

/-- Local Hilbert pairings in their first argument. -/
abbrev LocalPairings (K : Type) [Field K] [NumberField K] :=
  ∀ v : HeightOneSpectrum (𝓞 K), Units.ModPow (v.adicCompletion K) 2 →*
    ((v.adicCompletion K)ˣ →* ℤˣ)

/-- Product of the Kummer characters before zero extension at ramified primes. -/
lemma kummerLocal_mul (β : LocalPairings K) (x : 𝓘 → Kˣ) {b c : 𝓘}
    (hb : b ≠ 0) (hc : c ≠ 0) (v : 𝓟) :
    β v (kummerClass x (b*c) v) = β v (kummerClass x b v) * β v (kummerClass x c v) := by
  rw [kummerClass_mul x hb hc, map_mul]

/-- The tame conductor input for the chosen prime parameters and Hilbert pairings.
J. S. Milne, *Class Field Theory* v4.03, I §1.9 p. 23 and III Theorem 4.4(d),
Remark 4.5 pp. 113–114. At odd residue characteristic an odd valuation gives a
ramified quadratic extension, and a unit gives a split or unramified extension.
The prime parameters have divisor equal to their index away from `S`. -/
def KummerTameConductor (S : Finset 𝓟) (x : 𝓘 → Kˣ) (β : LocalPairings K) : Prop :=
  ∀ b : 𝓘, Squarefree b → (∀ v ∈ S, ¬v.asIdeal ∣ b) → ∀ v ∉ S,
    localConductorExponent v (β v (kummerClass x b v)) = multiplicity v.asIdeal b

/-- The conductor is the product of the local prime powers. -/
def kummerConductor (x : 𝓘 → Kˣ) (β : LocalPairings K) (b : 𝓘) : 𝓘 :=
  ∏ᶠ v : 𝓟, v.asIdeal ^ localConductorExponent v (β v (kummerClass x b v))

/-- Coprime equal-profile columns have locally trivial product throughout the
bad set, so the full finite conductor of their product is exactly `bc`. -/
theorem kummerConductor_of_same_profile (S : Finset 𝓟) (x : 𝓘 → Kˣ) (β : LocalPairings K)
    (tame : KummerTameConductor S x β) {b c : 𝓘} (hb : Squarefree b) (hc : Squarefree c)
    (hbc : IsCoprime b c) (good : ∀ v ∈ S, ¬v.asIdeal ∣ b*c)
    (cls : ∀ v ∈ S, kummerClass x b v = kummerClass x c v) :
    kummerConductor x β (b*c) = b*c := by
  have hs := squarefree_mul_iff.mpr ⟨hbc.isRelPrime, hb, hc⟩
  unfold kummerConductor
  refine Eq.trans ?_ (finprod_heightOneSpectrum_pow_multiplicity hs.ne_zero)
  apply finprod_congr
  intro v
  congr 1
  by_cases hv : v ∈ S
  · have hloc : kummerClass x (b*c) v = 1 := by
      rw [kummerClass_mul x hb.ne_zero hc.ne_zero, cls v hv, ← sq, Units.ModPow.pow_eq_one]
    rw [hloc, map_one, localConductorExponent_one, multiplicity_eq_zero_of_not_dvd (good v hv)]
  · exact tame _ hs good v hv

end Masullo.QRH.MeanSquare.General
