import Masullo.QRH.MeanSquare.OrderFamily
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-! # The quotient inertia test for primitive half-powers -/

noncomputable section
open Classical Ideal NumberField Filter IsDedekindDomain UniqueFactorizationMonoid
namespace Masullo.QRH.MeanSquare.HalfPower
open Comparison

variable {K : Type} [Field K] [NumberField K]
local notation "I" => Ideal (𝓞 K)
local notation "Char" => I →*₀ ℂ
abbrev LocalIntegers (p : PrimeIndex K) := (HeightOneSpectrum.ofPrime p.property).adicCompletionIntegers K

/-- Data for an abelian group of finite-order idèle class characters of trivial
infinite type. At an ideal, choose its idèle lift using fixed uniformisers.
Its value as a function of the character is the homomorphism `lift`. -/
structure RayData (K X : Type) [Field K] [NumberField K] [CommGroup X] where
  cond : X → Ideal (𝓞 K)
  ideal : X → Ideal (𝓞 K) →*₀ ℂ
  lift : Ideal (𝓞 K) → X →* Circle
  inertia : (p : PrimeIndex K) → X →* ((LocalIntegers p)ˣ →* Circle)

variable {X : Type} [CommGroup X] (A : RayData K X)

/-- Derived from Milne, *Class Field Theory* v4.03, V, Propositions 4.6–4.7,
pp. 173–174 and Remark 3.8, p. 158. Each character has a primitive ideal
representative, determined with its conductor by the values away from finitely
many primes (use the approximation in V, Proposition 1.6, p. 150). -/
def RayRealisation : Prop :=
  (∀ x, IsPrimitiveRayCharacter (A.cond x) (A.ideal x)) ∧
  Function.Injective (fun x => values (A.ideal x)) ∧
  ∀ x d δ, IsPrimitiveRayCharacter d δ → values δ = values (A.ideal x) → d = A.cond x

/-- Derived from Milne, V, Propositions 4.6–4.7, pp. 173–174. Outside the
conductor an ideal character is evaluated on any uniformiser lift. This applies
to powers and quotients by using their own primitive conductors. -/
def UnramifiedAgreement : Prop :=
  ∀ x a, a ≠ 0 → IsCoprime a (A.cond x) → A.ideal x a = (A.lift a x : ℂ)

/-- Local conductor criterion, derived from Milne, V, Remarks 3.8 and 3.28,
pp. 158 and 165. The exponent is at most m exactly when the character kills
the m-th unit subgroup, starting with all units at level zero. -/
def ConductorByUnits : Prop :=
  ∀ x (p : PrimeIndex K) m, multiplicity p.val (A.cond x) ≤ m ↔
    ∀ u : (LocalIntegers p)ˣ, (u.val - 1) ∈ (IsLocalRing.maximalIdeal (LocalIntegers p))^m →
      A.inertia p x u = 1

variable {A} {G : Type} [Group G] {c : Ideal (𝓞 K)} {cl : Ideal (𝓞 K) → G} {sign : G → G → ℂ}
variable {h : ℕ} {F : Ideal (𝓞 K) → X}

theorem pow_half_ne_one_iff {Y : Type*} [Group Y] {y : Y} (hh : h ≠ 0)
    (hn : y^(2*h) = 1) :
    y^h ≠ 1 ↔ (orderOf y).factorization 2 = (2*h).factorization 2 := by
  have hpos : 2*h ≠ 0 := by omega
  have dvd := orderOf_dvd_iff_pow_eq_one.mpr hn
  have nz : orderOf y ≠ 0 := fun e => hpos (by simpa [e] using dvd)
  have le := (Nat.factorization_le_iff_dvd nz hpos).mpr dvd
  have fac (p : ℕ) : (2*h).factorization p = (if 2 = p then 1 else 0) + h.factorization p := by
    simp [Nat.factorization_mul (by decide : 2 ≠ 0) hh, Nat.Prime.factorization Nat.prime_two,
      Finsupp.single_apply]
  change (¬ y^h = 1) ↔ _
  rw [← orderOf_dvd_iff_pow_eq_one, ← Nat.factorization_le_iff_dvd nz hh]
  constructor
  · intro H
    by_contra ne
    apply H
    intro p
    have hp := le p
    rw [fac] at hp
    by_cases e : 2 = p
    · subst p
      rw [fac] at ne
      simp only [ite_true] at hp ne
      omega
    · simpa [e] using hp
  · intro eq H
    have := H 2
    rw [eq, fac] at this
    simp at this

theorem conductor_dvd_power_source (ray : RayRealisation A) (det : ConductorByUnits A)
    (x : X) (j : ℕ) : A.cond (x^j) ∣ A.cond x := by
  apply (dvd_iff_multiplicity_le (ray.1 _).1.1 (ray.1 _).1.1).mpr
  intro p hp
  apply (det _ ⟨p,hp⟩ _).mpr
  intro u hu
  have hu' := (det x ⟨p,hp⟩ _).mp le_rfl u hu
  simp [map_pow, MonoidHom.pow_apply, hu']

theorem primitivePower (ray : RayRealisation A) (ag : UnramifiedAgreement A)
    (det : ConductorByUnits A) (x : X) (j : ℕ) :
    IsPrimitivePower j (A.cond x) (A.ideal x) (A.cond (x^j)) (A.ideal (x^j)) := by
  have dvd := conductor_dvd_power_source ray det x j
  refine ⟨ray.1 _, dvd, fun a ha hc => ?_⟩
  rw [ag _ a ha (hc.of_isCoprime_of_dvd_right dvd), ag _ a ha hc, map_pow, Circle.coe_pow]

theorem inertia_eq_one_iff (ray : RayRealisation A) (det : ConductorByUnits A)
    (p : PrimeIndex K) (x : X) : A.inertia p x = 1 ↔ ¬p.val ∣ A.cond x := by
  rw [← multiplicity_eq_zero (p.property.finiteMultiplicity_iff_ne_zero.mpr (ray.1 x).1.1),
    ← Nat.le_zero, det]
  constructor
  · intro e u _; simp [e]
  · intro H; ext u
    exact congrArg Subtype.val (H u (by simp))

theorem order_pow (ray : RayRealisation A) (ag : UnramifiedAgreement A)
    {n : ℕ} (law : OrderFamilyLaw n c (fun b => A.ideal (F b)) (fun b => A.cond (F b)) cl sign)
    {b : I} (hb : Good c b) : F b ^ n = 1 := by
  apply ray.2.1
  apply Germ.coe_eq.mpr
  filter_upwards [PrimeIndex.eventually_isCoprime (ray.1 (F b)).1.1,
    PrimeIndex.eventually_isCoprime (ray.1 (F b ^ n)).1.1,
    PrimeIndex.eventually_isCoprime (ray.1 1).1.1] with p hb' hn h1
  simpa [ag _ _ p.property.ne_zero hn, ag _ _ p.property.ne_zero h1, map_pow] using
    (show (A.lift p.val (F b) : ℂ)^n = 1 by
      rw [← ag _ _ p.property.ne_zero hb']; exact law.torsion b hb _ p.property.ne_zero hb')

theorem quotient_value (ag : UnramifiedAgreement A) (x y : X) {a : I} (ha : a ≠ 0)
    (hq : IsCoprime a (A.cond (x/y))) (hx : IsCoprime a (A.cond x)) (hy : IsCoprime a (A.cond y)) :
    A.ideal (x/y) a = A.ideal x a * star (A.ideal y a) := by
  rw [ag _ _ ha hq, ag _ _ ha hx, ag _ _ ha hy, div_eq_mul_inv, map_mul, map_inv,
    Circle.coe_mul, Circle.coe_inv_eq_conj]
  rfl

theorem quotient_conductor (ray : RayRealisation A) (ag : UnramifiedAgreement A)
    {n : ℕ} (law : OrderFamilyLaw n c (fun b => A.ideal (F b)) (fun b => A.cond (F b)) cl sign)
    {a b : I} (ha : Good c a) (hb : Good c b) (hab : IsCoprime a b) (he : cl a = cl b) :
    A.cond (F a / F b) = a*b := by
  obtain ⟨δ,hδ,hval⟩ := law.quotient _ _ ha hb hab he
  apply (ray.2.2 _ _ _ hδ ?_).symm
  apply Germ.coe_eq.mpr
  filter_upwards [PrimeIndex.eventually_isCoprime hδ.1.1, PrimeIndex.eventually_isCoprime (ray.1 (F a)).1.1,
    PrimeIndex.eventually_isCoprime (ray.1 (F b)).1.1, PrimeIndex.eventually_isCoprime (ray.1 (F a/F b)).1.1]
    with p hp hpa hpb hpq
  exact (hval _ p.property.ne_zero hp hpa hpb).trans (quotient_value ag _ _ p.property.ne_zero hpq hpa hpb).symm

/-- The quotient test [§1, (P)](../../../docs/gl-sieve/local-axiom.md#eq-p) for the powered conductor in [§3, (C3)](../../../docs/gl-sieve/cor12.md#eq-c3). The valuation is
the exponent of 2 in the finite order of the quotient on all local units. -/
def QuotientTest (h : ℕ) (A : RayData K X) (c : I) (F : I → X) {G : Type} (cl : I → G) : Prop :=
  ∀ a b, Good c a → Good c b → IsCoprime a b → cl a = cl b →
    ∀ p : PrimeIndex K, p.val ∣ a*b →
      (orderOf (A.inertia p (F a / F b))).factorization 2 = (2*h).factorization 2

/-- Every prime in an eligible squarefree conductor survives precisely under (P). -/
theorem quotientTest_iff (ray : RayRealisation A) (ag : UnramifiedAgreement A)
    (det : ConductorByUnits A) (hh : h ≠ 0)
    (law : OrderFamilyLaw (2*h) c (fun b => A.ideal (F b)) (fun b => A.cond (F b)) cl sign) :
    QuotientTest h A c F cl ↔ ∀ a b, Good c a → Good c b → IsCoprime a b → cl a = cl b →
      A.cond (F a^h / F b^h) = a*b := by
  have localTest {a b : I} (ha : Good c a) (hb : Good c b) (p : PrimeIndex K) :
      p.val ∣ A.cond ((F a/F b)^h) ↔
        (orderOf (A.inertia p (F a/F b))).factorization 2 = (2*h).factorization 2 := by
    rw [← pow_half_ne_one_iff hh (show (A.inertia p (F a/F b))^(2*h) = 1 by
      rw [← map_pow, div_pow, order_pow ray ag law ha, order_pow ray ag law hb, div_one, map_one]),
      ← map_pow]
    simp only [ne_eq, inertia_eq_one_iff ray det, not_not]
  constructor
  · intro test a b ha hb cp he
    rw [← div_pow]
    have org := quotient_conductor ray ag law ha hb cp he
    have dvd := conductor_dvd_power_source ray det (F a/F b) h
    rw [org] at dvd
    apply dvd_antisymm dvd
    apply dvd_of_prime_support (squarefree_mul_iff.mpr ⟨cp.isRelPrime,ha.1,hb.1⟩)
    intro p hp hd
    exact (localTest ha hb ⟨p,hp⟩).mpr (test a b ha hb cp he ⟨p,hp⟩ hd)
  · intro cond a b ha hb cp he p hd
    apply (localTest ha hb p).mp
    rwa [div_pow, cond a b ha hb cp he]

end Masullo.QRH.MeanSquare.HalfPower
