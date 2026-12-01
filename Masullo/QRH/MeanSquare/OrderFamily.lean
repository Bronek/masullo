import Masullo.QRH.MeanSquare.FamilySignRows

/-! # Finite order Hecke families and primitive induction -/

open Ideal NumberField
namespace Masullo.QRH.MeanSquare
open Comparison

variable {K : Type} [Field K] [NumberField K]
local notation "I" => Ideal (𝓞 K)
local notation "Char" => I →*₀ ℂ

/-- The witnesses to Goldmakher–Louvel Definition 1, (1)–(3), pp. 193–194.
The exact modulus in (3) is that of the primitive quotient (arXiv:1112.1642v2, §2).
Powering this quotient gives [§3, (C3)](../../../docs/gl-sieve/cor12.md#eq-c3). -/
structure OrderFamilyLaw (n : ℕ) (c : I) (χ : I → Char) (f : I → I)
    {G : Type} [Group G] (cl : I → G) (sign : G → G → ℂ) : Prop where
  primitive : ∀ b, Good c b → IsPrimitiveRayCharacter (f b) (χ b)
  torsion : ∀ b, Good c b → ∀ a, a ≠ 0 → IsCoprime a (f b) → χ b a ^ n = 1
  class_one : cl 1 = 1
  class_mul : ∀ a b, a ≠ 0 → b ≠ 0 → IsCoprime a c → IsCoprime b c → cl (a*b) = cl a * cl b
  sign_pow : ∀ i j, sign i j ^ n = 1
  reciprocity : ∀ a b, Good c a → Good c b → IsCoprime a b → χ a b = χ b a * sign (cl a) (cl b)
  quotient : ∀ a b, Good c a → Good c b → IsCoprime a b → cl a = cl b →
    ∃ δ : Char, IsPrimitiveRayCharacter (a*b) δ ∧ ∀ d, d ≠ 0 → IsCoprime d (a*b) →
      IsCoprime d (f a) → IsCoprime d (f b) → δ d = χ a d * star (χ b d)

/-- Goldmakher–Louvel, Definition 1, including the roots of unity in the base field. -/
def IsOrderHeckeFamily (n : ℕ) (c : I) (χ : I → Char) (f : I → I) : Prop :=
  2 ≤ n ∧ (∃ ζ : K, IsPrimitiveRoot ζ n) ∧
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (cl : I → G) (sign : G → G → ℂ),
      OrderFamilyLaw n c χ f cl sign

/-- Primitive induction of the pointwise power. Values at primes of the old
conductor may be restored when the conductor drops. -/
def IsPrimitivePower (j : ℕ) (f : I) (χ : Char) (d : I) (ψ : Char) : Prop :=
  IsPrimitiveRayCharacter d ψ ∧ d ∣ f ∧ ∀ a, a ≠ 0 → IsCoprime a f → ψ a = χ a ^ j

/-- At even order n = 2h, ψ is the family of primitive representatives
inducing (χ b)^h on starred indices, with d recording their finite conductors. -/
def IsPrimitiveHalfPower (h : ℕ) (c : I) (χ : I → Char) (f : I → I)
    (ψ : I → Char) (d : I → I) : Prop :=
  ∀ b, Good c b → IsPrimitivePower h (f b) (χ b) (d b) (ψ b)

omit [NumberField K] in
theorem IsQuadraticHeckeFamily.order_four {c : I} {χ : I → Char} {f : I → I}
    (family : IsQuadraticHeckeFamily c χ f) (root : ∃ ζ : K, IsPrimitiveRoot ζ 4) :
    IsOrderHeckeFamily 4 c χ f := by
  obtain ⟨G, _, _, cl, sign, ho, hm, hs, law⟩ := family.2
  refine ⟨by decide, root, G, ‹Group G›, ‹Finite G›, cl, sign,
    fun b hb => (family.1 b hb.1 hb.2).1, ?_, ho, hm, ?_,
    fun a b ha hb hab => (law a b ha.1 ha.2 hb.1 hb.2 hab).1,
    fun a b ha hb hab => (law a b ha.1 ha.2 hb.1 hb.2 hab).2⟩
  · intro b hb a ha haf
    rw [show 4 = 2*2 by decide, pow_mul, (family.1 b hb.1 hb.2).2 a ha haf, one_pow]
  · intro i j
    rw [show 4 = 2*2 by decide, pow_mul, hs, one_pow]

omit [NumberField K] in
theorem OrderFamilyLaw.quadratic {c : I} {χ : I → Char} {f : I → I} {G : Type}
    [Group G] [Finite G] {cl : I → G} {sign : G → G → ℂ} (law : OrderFamilyLaw 2 c χ f cl sign) :
    IsQuadraticHeckeFamily c χ f :=
  ⟨fun b hb hc => ⟨law.primitive b ⟨hb,hc⟩, law.torsion b ⟨hb,hc⟩⟩,
    G, inferInstance, inferInstance, cl, sign, law.class_one, law.class_mul, law.sign_pow,
    fun a b ha hac hb hbc hab => ⟨law.reciprocity a b ⟨ha,hac⟩ ⟨hb,hbc⟩ hab,
      law.quotient a b ⟨ha,hac⟩ ⟨hb,hbc⟩ hab⟩⟩

end Masullo.QRH.MeanSquare
