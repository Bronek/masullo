import Masullo.QRH.MeanSquare.General.KummerFixedGcd

/-! # The ray character and the Definition 1 comparison family -/

noncomputable section

open Classical Ideal NumberField IsDedekindDomain HeightOneSpectrum UniqueFactorizationMonoid Finset

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
local notation "𝓟" => HeightOneSpectrum (𝓞 k)

variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S

/-- This hypothesis combines three facts from J. S. Milne, *Class Field Theory*, v4.03.
For a Kummer parameter x, local reciprocity acts on √x by the Hilbert symbol (x, ·)ᵥ
(III, Remark 4.5, p. 114). The resulting idèle class character induces a ray class
character (V, Theorem 5.3(a), p. 179, and Propositions 4.6–4.7, pp. 173–174).
Its primitive conductor has finite part equal to the product of the local conductor
powers (V, Remarks 3.8 and 3.28, pp. 158 and 165). Total positivity makes the real
components trivial. -/
def KummerRayRealisation : Prop :=
  ∀ b : 𝓘, Squarefree b → IsCoprime b s₀ →
    IsPrimitiveRayCharacter (kummerConductor x B.local b) (kummerIdealCharacter x B π b)

theorem kummerQuadratic (b a : 𝓘) :
    kummerIdealCharacter x B π b a = 0 ∨ kummerIdealCharacter x B π b a ^ 2 = 1 := by
  by_cases ha : a = 0
  · exact Or.inl (ha ▸ map_zero _)
  have hp (p : 𝓘) : kummerPrimeValue x B π b p = 0 ∨ kummerPrimeValue x B π b p ^ 2 = 1 := by
    unfold kummerPrimeValue
    split
    · dsimp only
      split
      · right
        norm_cast
        rw [Int.units_sq]
        rfl
      · exact Or.inl rfl
    · exact Or.inl rfl
  change (if a = 0 then 0 else _) = 0 ∨ (if a = 0 then 0 else _)^2 = (1:ℂ)
  rw [ite_eq_right ha]
  generalize normalizedFactors a = l
  induction l using Multiset.induction_on with
  | empty => simp
  | cons p t ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, mul_pow]
    rcases hp p with h | h <;> rcases ih with h' | h' <;> simp [h, h']

private lemma prime_eval (b : 𝓘) {p : 𝓘} (hp : Prime p) :
    kummerIdealCharacter x B π b p = kummerPrimeValue x B π b p := by
  simp [kummerIdealCharacter, fromPrimeValues, show p ≠ ⊥ from hp.ne_zero, normalizedFactors_irreducible hp.irreducible]

/-- Away from the bad set the full ideal character has the good matrix values.
The same holds on any ideal on which the full character is nonzero. -/
theorem kummerIdealCharacter_eq_good (ht : KummerTameConductor S x B.local) {b a : 𝓘}
    (hb : Squarefree b) (hg : IsCoprime b s₀)
    (ha : IsCoprime a s₀ ∨ kummerIdealCharacter x B π b a ≠ 0) :
    kummerIdealCharacter x B π b a = goodIdealCharacter x B π b a := by
  apply fromPrimeValues_congr
  intro p hp
  have pr := prime_of_normalized_factor p hp
  let v := HeightOneSpectrum.ofPrime pr
  have hv : v.asIdeal = p := rfl
  have he : (localConductorExponent v (B.local v (kummerClass x b v)) = 0) ↔ ¬ p ∣ b := by
    by_cases h : v ∈ S
    · have hn : ¬p ∣ b := avoids_badRadical hg v h
      apply iff_of_true _ hn
      rcases ha with hgood | hnz
      · exact False.elim (avoids_badRadical hgood v h (dvd_of_mem_normalizedFactors hp))
      · by_contra hcond
        obtain ⟨q,hq⟩ := dvd_of_mem_normalizedFactors hp
        have h0 : kummerPrimeValue x B π b p = 0 := by
          unfold kummerPrimeValue
          simp only [pr, ↓reduceDIte]
          exact ite_eq_right hcond
        exact hnz (by rw [hq, map_mul, prime_eval x B π b pr, h0, zero_mul])
    · rw [ht b hb (avoids_badRadical hg) v h, hv, multiplicity_eq_zero (pr.finiteMultiplicity_iff_ne_zero.mpr hb.ne_zero)]
  simp only [kummerPrimeValue, goodPrimeValue, pr, ↓reduceDIte]
  by_cases hd : p ∣ b
  · rw [ite_eq_left hd, ite_eq_right (he.not.mpr (not_not.mpr hd))]
  · rw [ite_eq_right hd, ite_eq_left (he.mpr hd)]
    rfl

/-- Definition 1 for the Kummer comparison at the bad-prime radical. The ray
class input identifies the conductor of each single column. Lean proves the
reciprocity classes and the exact-conductor primitive product in condition (3). -/
theorem kummerDefinitionOne (ht : KummerTameConductor S x B.local)
    (recip : KummerReciprocity x B π S) (ray : KummerRayRealisation x B π S) :
    IsQuadraticHeckeFamily s₀ (kummerIdealCharacter x B π) (kummerConductor x B.local) := by
  constructor
  · intro b hb hbs
    refine ⟨ray b hb hbs, fun a ha hab => (kummerQuadratic x B π b a).resolve_left ?_⟩
    exact ((ray b hb hbs).1.2.1 a).mpr ⟨ha,hab⟩
  let V := (v : S) → Units.ModPow (v.val.adicCompletion k) 2
  let cl (a : 𝓘) : V := fun v => kummerClass x a v.val
  let sg (u w : V) : ℤˣ := ∏ v : S, B v.val (u v) (w v)
  refine ⟨V, inferInstance, finiteAdicProfiles S, cl, fun u w => ((sg u w : ℤ) : ℂ), ?_, ?_, ?_, ?_⟩
  · funext v
    change kummerClass x (1 : 𝓘) _ = 1
    simp only [kummerClass, kummerParameter, normalizedFactors_one, Multiset.map_zero, Multiset.prod_zero, map_one]
    rfl
  · intro a b ha hb _ _
    funext v
    exact kummerClass_mul x ha hb _
  · intro u w
    change ((sg u w : ℤ) : ℂ)^2 = 1
    rcases Int.units_eq_one_or (sg u w) with h | h <;> simp [h]
  · intro a b ha has hb hbs hab
    constructor
    · rw [kummerIdealCharacter_eq_good x B π S ht ha has (Or.inl hbs),
        kummerIdealCharacter_eq_good x B π S ht hb hbs (Or.inl has), recip a b ha hb has hbs, mul_comm]
      congr 1
      change (↑(↑(∏ v ∈ S, B v (kummerClass x a v) (kummerClass x b v)) : ℤ) : ℂ) = _
      rw [← Finset.prod_coe_sort]
    · intro cls
      have hcl (v : 𝓟) (hv : v ∈ S) := congrFun cls ⟨v,hv⟩
      have good := has.mul_left hbs
      have hcond := kummerConductor_of_same_profile S x B.local ht ha hb hab (avoids_badRadical good) hcl
      have hr := ray _ (squarefree_mul_iff.mpr ⟨hab.isRelPrime,ha,hb⟩) good
      rw [hcond] at hr
      refine ⟨kummerIdealCharacter x B π (a*b), hr, ?_⟩
      intro d hd _ hda hdb
      have h₁ := ((ray a ha has).1.2.1 d).mpr ⟨hd,hda⟩
      have h₂ := ((ray b hb hbs).1.2.1 d).mpr ⟨hd,hdb⟩
      have hreal : star (kummerIdealCharacter x B π b d) = kummerIdealCharacter x B π b d := by
        rcases sq_eq_one_iff.mp ((kummerQuadratic x B π b d).resolve_left h₂) with h | h <;> simp [h]
      rw [hreal, kummerIdealCharacter_eq_good x B π S ht ha has (Or.inr h₁),
        kummerIdealCharacter_eq_good x B π S ht hb hbs (Or.inr h₂)]
      exact kummerProductValue x B π S ht ha hb hab good hcl d

end Masullo.QRH.MeanSquare.General
