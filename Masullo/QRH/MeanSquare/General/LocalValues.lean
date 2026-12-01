import Masullo.QRH.MeanSquare.General.DivisorSums

/-! # Uniformiser values and the ideal values of a quadratic character -/

noncomputable section

open NumberField Ideal UniqueFactorizationMonoid
open Classical

namespace Masullo.QRH.MeanSquare.General

variable {A : Type*} [CommGroup A]

/-- Triviality on the local units. The ambient group is the local multiplicative group. -/
def Unramified (U : Subgroup A) (χ : A →* ℤˣ) : Prop := ∀ u ∈ U, χ u = 1

/-- The zero extension used for primitive ideal characters. -/
def primeValue (U : Subgroup A) (π : A) (χ : A →* ℤˣ) : ℂ :=
  if Unramified U χ then ((χ π : ℤˣ) : ℤ) else 0

lemma unramified_mul_left {U : Subgroup A} {χ ψ : A →* ℤˣ} (h : Unramified U χ) :
    Unramified U (χ*ψ) ↔ Unramified U ψ := by
  unfold Unramified
  simp only [MonoidHom.mul_apply]
  constructor <;> intro e u hu <;> simpa [h u hu] using e u hu

lemma primeValue_mul_of_unramified {U : Subgroup A} {χ ψ : A →* ℤˣ}
    (π : A) (h : Unramified U χ ∨ Unramified U ψ) :
    primeValue U π (χ*ψ) = primeValue U π χ * primeValue U π ψ := by
  have left (x y : A →* ℤˣ) (hx : Unramified U x) :
      primeValue U π (x*y) = primeValue U π x * primeValue U π y := by
    by_cases hy : Unramified U y <;> simp [primeValue, hx, hy, unramified_mul_left hx]
  rcases h with h | h
  · exact left _ _ h
  · rw [mul_comm χ ψ, left _ _ h, mul_comm]

/-- At a bad prime use the two individual uniformiser signs, even when both
primitive characters vanish on the prime ideal. The result is independent of
multiplying the uniformiser by a local unit. -/
theorem uniformiser_product {U : Subgroup A} {χ ψ : A →* ℤˣ}
    (h : Unramified U (χ*ψ)) (π u : A) (hu : u ∈ U) :
    primeValue U (π*u) (χ*ψ) = ((χ π : ℤˣ) : ℤ) * (((ψ π : ℤˣ) : ℤ) : ℂ) := by
  simp [primeValue, h, map_mul (χ*ψ), h u hu]

lemma unramified_of_same_units {U : Subgroup A} {χ ψ : A →* ℤˣ}
    (h : ∀ u ∈ U, χ u = ψ u) : Unramified U (χ*ψ) := by
  intro u hu
  simpa only [MonoidHom.mul_apply, h u hu, ← sq] using Int.units_sq (ψ u)

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)

/-- Extend values on individual primes multiplicatively over the factorisation
of a nonzero integral ideal. The value at the zero ideal is zero. -/
def fromPrimeValues (f : 𝓘 → ℂ) : 𝓘 →*₀ ℂ where
  toFun a := if a = 0 then 0 else ((normalizedFactors a).map f).prod
  map_zero' := by simp
  map_one' := by simp only [one_ne_zero, ↓reduceIte, normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero]
  map_mul' a b := by
    by_cases ha : a = 0
    · simp [ha]
    by_cases hb : b = 0
    · simp [hb]
    simp only [ite_eq_right ha, ite_eq_right hb, ite_eq_right (mul_ne_zero ha hb), normalizedFactors_mul ha hb,
      Multiset.map_add, Multiset.prod_add]

lemma fromPrimeValues_congr {f g : 𝓘 → ℂ} (a : 𝓘)
    (h : ∀ p ∈ normalizedFactors a, f p = g p) : fromPrimeValues f a = fromPrimeValues g a := by
  by_cases ha : a = 0
  · simp only [ha, map_zero]
  simp only [fromPrimeValues, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, ite_eq_right ha]
  rw [Multiset.map_congr rfl h]

lemma fromPrimeValues_mul (f g : 𝓘 → ℂ) (a : 𝓘) :
    fromPrimeValues (fun p => f p * g p) a = fromPrimeValues f a * fromPrimeValues g a := by
  by_cases ha : a = 0
  · simp only [ha, map_zero, mul_zero]
  simp only [fromPrimeValues, MonoidWithZeroHom.coe_mk, ZeroHom.coe_mk, ite_eq_right ha, Multiset.prod_map_mul]

/-- The Kummer parameter obtained by multiplying the chosen prime parameters
with their multiplicities, or its image in any abelian group of local square classes. -/
def kummerParameter {G : Type*} [CommMonoid G] (x : 𝓘 → G) (b : 𝓘) :=
  ((normalizedFactors b).map x).prod

theorem kummerParameter_mul {G : Type*} [CommMonoid G] (x : 𝓘 → G) {b c : 𝓘}
    (hb : b ≠ 0) (hc : c ≠ 0) :
    kummerParameter x (b*c) = kummerParameter x b * kummerParameter x c := by
  simp [kummerParameter, normalizedFactors_mul hb hc]

/-- The product of local square-class groups at a finite set of places is finite
when each local square-class group is finite. -/
theorem finiteLocalProfiles {ι : Type*} (S : Finset ι) (V : ι → Type*) [∀ i, Finite (V i)] :
    Finite ((p : S) → V p) := Pi.finite

/-- Formula [(2)](../../../../docs/gl-sieve/report.md#eq-2 "Report, §2"), for local components of a pair of quadratic characters. On the
bad set the product is unramified. Outside it at least one factor is unramified.
Every common-ramification cancellation at a bad prime uses the uniformiser signs. -/
theorem badPrimeSeparation {A : 𝓘 → Type*} [∀ p, CommGroup (A p)]
    (U : ∀ p, Subgroup (A p)) (π : ∀ p, A p) (χ ψ : ∀ p, A p →* ℤˣ)
    (S : Finset 𝓘)
    (hbad : ∀ p ∈ S, Unramified (U p) (χ p * ψ p))
    (hgood : ∀ p, Prime p → p ∉ S → Unramified (U p) (χ p) ∨ Unramified (U p) (ψ p))
    (a h : 𝓘) (ha : ∀ p ∈ normalizedFactors a, p ∉ S) :
    let value (x : ∀ p, A p →* ℤˣ) := fromPrimeValues (fun p => primeValue (U p) (π p) (x p))
    let phase (x : ∀ p, A p →* ℤˣ) := fromPrimeValues (fun p =>
      if p ∈ S then (((x p (π p) : ℤˣ) : ℤ) : ℂ) else primeValue (U p) (π p) (x p))
    value (fun p => χ p * ψ p) (h*a) =
      (phase χ h * value χ a) * (phase ψ h * value ψ a) := by
  dsimp only
  rw [map_mul]
  have pair := fun p (hp : Prime p) (hs : p ∉ S) =>
    primeValue_mul_of_unramified (π p) (hgood p hp hs)
  have e₁ := fromPrimeValues_congr (f := fun p => primeValue (U p) (π p) (χ p * ψ p))
    (g := fun p =>
      (if p ∈ S then (((χ p (π p) : ℤˣ) : ℤ) : ℂ) else primeValue (U p) (π p) (χ p)) *
      (if p ∈ S then (((ψ p (π p) : ℤˣ) : ℤ) : ℂ) else primeValue (U p) (π p) (ψ p))) h (by
        intro p hp
        by_cases hs : p ∈ S
        · simp [hs, primeValue, hbad p hs]
        · simpa only [hs, ↓reduceIte] using pair p (prime_of_normalized_factor _ hp) hs)
  have e₂ := fromPrimeValues_congr (f := fun p => primeValue (U p) (π p) (χ p * ψ p))
    (g := fun p => primeValue (U p) (π p) (χ p) * primeValue (U p) (π p) (ψ p)) a
    (fun p hp => pair p (prime_of_normalized_factor _ hp) (ha p hp))
  rw [e₁, e₂, fromPrimeValues_mul, fromPrimeValues_mul]
  ring

end Masullo.QRH.MeanSquare.General
