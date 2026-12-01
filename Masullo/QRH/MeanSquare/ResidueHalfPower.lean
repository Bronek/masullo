import Masullo.QRH.MeanSquare.HalfPowerSieve
import Mathlib.GroupTheory.QuotientGroup.UnitsModPow
import Mathlib.RingTheory.DedekindDomain.Factorization

/-! # The BGL power residue symbol on squarefree ideals

The radicands come from BGL, arXiv:1112.1650v1, Appendix II. See
[§4, (H4)](../../../docs/gl-sieve/local-axiom.md#eq-h4) for the conductor and
[§4 of the corollary note](../../../docs/gl-sieve/cor12.md#sec-4) for their use in BGL Lemma 3.5 after (3.10). The inputs below
are specialisations of the local and global symbol laws to these radicands.
In particular neither a GL family law nor a conductor of a quotient is an input.
-/

noncomputable section
open Classical Ideal NumberField IsDedekindDomain
open scoped nonZeroDivisors
namespace Masullo.QRH.MeanSquare.Residue
open Comparison HalfPower

variable {K X H : Type} [Field K] [NumberField K] [CommGroup X] [CommGroup H]
local notation "I" => Ideal (𝓞 K)
abbrev Colours (H : Type) [CommGroup H] (n : ℕ) := H ⧸ (powMonoidHom (α := H) n).range
abbrev Completion (p : PrimeIndex K) := (HeightOneSpectrum.ofPrime p.property).adicCompletion K
abbrev Pairings (K : Type) [Field K] [NumberField K] (n : ℕ) :=
  (p : PrimeIndex K) → Units.ModPow (Completion p) n →* (Units.ModPow (Completion p) n →* Circle)

def localClass (n : ℕ) (p : PrimeIndex K) (t : Kˣ) : Units.ModPow (Completion p) n :=
  (Units.map (algebraMap K (Completion p)).toMonoidHom t : (Completion p)ˣ)

def exponent (p : PrimeIndex K) (t : Kˣ) : ℤ :=
  FractionalIdeal.count K (HeightOneSpectrum.ofPrime p.property)
    (FractionalIdeal.spanSingleton (𝓞 K)⁰ (t : K))

/-- H is the supplied finite ray class group; the colours are H/Hⁿ. -/
structure Data (K X H : Type) [Field K] [NumberField K] [CommGroup X] [CommGroup H] (n : ℕ) where
  c : Ideal (𝓞 K)
  S : Finset (PrimeIndex K)
  rayClass : Ideal (𝓞 K) → H
  radicand : Ideal (𝓞 K) → Kˣ
  representative : Colours H n → Kˣ
  artin : Units.ModPow K n →* X
  hilbert : Pairings K n

variable {n : ℕ} (D : Data K X H n)
def Data.colour (b : I) : Colours H n := QuotientGroup.mk (D.rayClass b)
def Data.column (b : I) : X := D.artin (D.radicand b : Units.ModPow K n)

def badProduct (S : Finset (PrimeIndex K)) (B : Pairings K n) (u v : Kˣ) : Circle :=
  ∏ p ∈ S, B p (localClass n p v) (localClass n p u)

def Data.sign (i j : Colours H n) : ℂ :=
  (badProduct D.S D.hilbert (D.representative i) (D.representative j) : ℂ)

/-- Derived representative data from Blomer–Goldmakher–Louvel, arXiv:1112.1650v1,
Appendix II, p. 20. From b = (x)Egⁿ take t = x m_E, with x a local n-th
power throughout S. Off S the following congruence is for squarefree b. -/
def RayRepresentatives : Prop :=
  D.c ≠ 0 ∧ (∀ p : PrimeIndex K, p ∈ D.S ↔ p.val ∣ D.c) ∧
  D.rayClass 1 = 1 ∧
  (∀ a b : I, a ≠ 0 → b ≠ 0 → IsCoprime a D.c → IsCoprime b D.c →
    D.rayClass (a*b) = D.rayClass a * D.rayClass b) ∧
  ∀ b, Good D.c b →
    (∀ p ∈ D.S, localClass n p (D.radicand b) = localClass n p (D.representative (D.colour b))) ∧
    ∀ p ∉ D.S, exponent p (D.radicand b) ≡ (if p.val ∣ b then 1 else 0) [ZMOD (n : ℤ)]

/-- Derived Kummer/Artin ray realisation. Sharifi, *Algebraic Number Theory*,
Definition 9.3.2 and Proposition 9.3.4, p. 195, identify the local action on a
radical; Lemma 10.10.5, p. 256 identifies good prime values. Ray realisation,
conductor and ideal evaluation are Milne V, pp. 158, 165, 173–174 as in the three
constituent predicates. BGL v1, Appendix II, p. 20 chooses the primitive Artin
character. Two allowed radicands differ by local n-th powers at S and by
valuations divisible by n off S. Their unramified ratio factors through the
trivial S-ideal class group, so a single choice represents the column. -/
def KummerArtinRay (A : RayData K X) : Prop :=
  RayRealisation A ∧ UnramifiedAgreement A ∧ ConductorByUnits A ∧
  ∀ (p : PrimeIndex K) (t : Kˣ) (u : (LocalIntegers p)ˣ),
    A.inertia p (D.artin (t : Units.ModPow K n)) u =
      D.hilbert p (localClass n p t)
        ((Units.map (algebraMap (LocalIntegers p) (Completion p)).toMonoidHom u : (Completion p)ˣ) :
          Units.ModPow (Completion p) n)

abbrev ResidueUnits (p : PrimeIndex K) := (IsLocalRing.ResidueField (LocalIntegers p))ˣ

def reduceUnit (p : PrimeIndex K) : (LocalIntegers p)ˣ →* ResidueUnits p :=
  Units.map (IsLocalRing.residue (LocalIntegers p)).toMonoidHom

/-- Sharifi, Theorem 9.3.8, p. 197, specialised to a unit in the second
argument. This specialisation requires μₙ ⊂ K. Away from n these roots
reduce injectively into the residue units, so n divides their order Np−1.
Requiring this divisibility at every p outside S forces every prime over n
into S, since its residue characteristic divides Np. The embedding ι
identifies the character values with complex roots of unity. -/
def TameUnitFormula (A : RayData K X) : Prop :=
  ∀ p ∉ D.S, n ∣ Nat.card (ResidueUnits p) ∧
    ∃ ι : ResidueUnits p →* Circle, Function.Injective ι ∧ ∀ t : Kˣ,
      A.inertia p (D.artin (t : Units.ModPow K n)) =
        (((ι.comp (reduceUnit p)) ^ (Nat.card (ResidueUnits p) / n))⁻¹) ^ exponent p t

/-- Derived coprime-support specialisation of the printed product formula,
Sharifi, Lemma 10.10.7 and Theorem 10.10.8, p. 257. Lemma 10.10.5, p. 256
and the tame formula evaluate the factors outside S on the ideal lifts. The
complex places contribute one. The bad factors here still use the radicands. -/
def HilbertProductFormula (A : RayData K X) : Prop :=
  ∀ a b, Good D.c a → Good D.c b → IsCoprime a b →
    A.lift b (D.column a) = A.lift a (D.column b) *
      badProduct D.S D.hilbert (D.radicand a) (D.radicand b)

/-- Compatibility of the n-symbol with its quadratic half-power, derived by
acting on (ⁿ√t)ʰ = √t in Sharifi, Definition 9.3.2 and Proposition 9.3.4,
p. 195. Only its evaluation on the bad-place representatives is needed here. -/
def SymbolPowering {h : ℕ} (D : Data K X H (2*h)) (B₂ : Pairings K 2) : Prop :=
  ∀ p ∈ D.S, ∀ t w : Kˣ, (D.hilbert p (localClass (2*h) p t) (localClass (2*h) p w))^h =
    B₂ p (localClass 2 p t) (localClass 2 p w)

variable {D} {A : RayData K X}

private theorem tame_columns (rep : RayRepresentatives D) (tame : TameUnitFormula D A)
    (p : PrimeIndex K) (hp : p ∉ D.S) :
    ∃ η : (LocalIntegers p)ˣ →* Circle, orderOf η = n ∧
      (∀ u : (LocalIntegers p)ˣ, u.val - 1 ∈ IsLocalRing.maximalIdeal (LocalIntegers p) → η u = 1) ∧
      ∀ b, Good D.c b → A.inertia p (D.column b) = if p.val ∣ b then η else 1 := by
  obtain ⟨dvd,ι,inj,formula⟩ := tame p hp
  let : Finite (IsLocalRing.ResidueField (LocalIntegers p)) :=
    General.finiteAdicResidueField (HeightOneSpectrum.ofPrime p.property)
  let θ := ι.comp (reduceUnit p)
  obtain ⟨g,hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := ResidueUnits p)
  obtain ⟨r,hr⟩ := IsLocalRing.residue_surjective (g : IsLocalRing.ResidueField (LocalIntegers p))
  let u := ((IsLocalRing.residue_ne_zero_iff_isUnit r).mp (hr ▸ g.ne_zero)).unit
  have hu : reduceUnit p u = g := Units.ext hr
  have full : orderOf θ = Nat.card (ResidueUnits p) := by
    apply Nat.dvd_antisymm
    · apply orderOf_dvd_iff_pow_eq_one.mpr
      ext v
      change (ι (reduceUnit p v) : ℂ) ^ Nat.card (ResidueUnits p) = 1
      rw [← Circle.coe_pow, ← map_pow, pow_card_eq_one', map_one,Circle.coe_one]
    · rw [← hg, ← orderOf_injective ι inj g, ← hu]
      apply orderOf_dvd_iff_pow_eq_one.mpr
      exact DFunLike.congr_fun (pow_orderOf_eq_one θ) u
  let η := (θ ^ (Nat.card (ResidueUnits p) / n))⁻¹
  have ord : orderOf η = n := by
    dsimp only [η]
    rw [orderOf_inv, ← full, orderOf_pow_orderOf_div (by rw [full]; exact Nat.card_pos.ne') (full ▸ dvd)]
  refine ⟨η,ord,?_,fun b hb => ?_⟩
  · intro v hv
    have red : reduceUnit p v = 1 := Units.ext (Ideal.Quotient.eq.mpr hv)
    simp [η,θ,MonoidHom.pow_apply,red]
  · rw [Data.column, formula]
    have modEq := (rep.2.2.2.2 b hb).2 p hp
    have e : exponent p (D.radicand b) ≡ (if p.val ∣ b then 1 else 0) [ZMOD (orderOf η : ℤ)] := by
      simpa only [ord] using modEq
    simpa only [apply_ite (fun (i : ℤ) => η^i),zpow_one,zpow_zero] using
      (zpow_eq_zpow_iff_modEq.mpr e : η ^ exponent p (D.radicand b) = _)

private theorem prime_support (rep : RayRepresentatives D) (ray : KummerArtinRay D A)
    (tame : TameUnitFormula D A) (hn : 1 < n) {b : I} (hb : Good D.c b)
    (p : PrimeIndex K) (hp : p ∉ D.S) :
    p.val ∣ A.cond (D.column b) ↔ p.val ∣ b := by
  obtain ⟨η,ord,_,col⟩ := tame_columns rep tame p hp
  have ne : η ≠ 1 := fun e => by simp [e] at ord; omega
  rw [← not_iff_not, ← inertia_eq_one_iff ray.1 ray.2.2.1, col b hb]
  split_ifs <;> simp_all

theorem coprime_conductor (rep : RayRepresentatives D) (ray : KummerArtinRay D A)
    (tame : TameUnitFormula D A) (hn : 1 < n) {a b : I} (ha : Good D.c a) (hb : Good D.c b)
    (cp : IsCoprime a b) : IsCoprime a (A.cond (D.column b)) := by
  apply coprime_of_relPrime ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors ha.1.ne_zero).mpr ?_)
  intro p hpa hpf pr
  have off : (⟨p,pr⟩ : PrimeIndex K) ∉ D.S := fun h =>
    pr.not_isUnit (ha.2.isRelPrime hpa ((rep.2.1 _).mp h))
  exact pr.not_isUnit (cp.isRelPrime hpa ((prime_support rep ray tame hn hb ⟨p,pr⟩ off).mp hpf))

private theorem quotient_exact (rep : RayRepresentatives D) (ray : KummerArtinRay D A)
    (tame : TameUnitFormula D A) (hn : 1 < n) {a b : I} (ha : Good D.c a) (hb : Good D.c b)
    (cp : IsCoprime a b) (cl : D.colour a = D.colour b) :
    A.cond (D.column a / D.column b) = a*b := by
  let x := D.column a / D.column b
  have sf := squarefree_mul_iff.mpr ⟨cp.isRelPrime,ha.1,hb.1⟩
  apply associated_iff_eq.mp
  apply (UniqueFactorizationMonoid.associated_iff_multiplicity_eq (ray.1.1 x).1.1 sf.ne_zero).mpr
  intro p pr
  let v : PrimeIndex K := ⟨p,pr⟩
  have src : multiplicity p (a*b) ≤ 1 := by
    have bound := ((squarefree_iff_emultiplicity_le_one _).mp sf p).resolve_right pr.not_isUnit
    rwa [(pr.finiteMultiplicity_iff_ne_zero.mpr sf.ne_zero).emultiplicity_eq_multiplicity,
      ← ENat.natCast_one, ENat.natCast_le_natCast] at bound
  have z := multiplicity_eq_zero (pr.finiteMultiplicity_iff_ne_zero.mpr sf.ne_zero)
  have zx := multiplicity_eq_zero (pr.finiteMultiplicity_iff_ne_zero.mpr (ray.1.1 x).1.1)
  have unram := (inertia_eq_one_iff ray.1 ray.2.2.1 v x).trans zx.symm
  by_cases bad : v ∈ D.S
  · have pc := (rep.2.1 _).mp bad
    have neither : ¬p ∣ a*b := fun hd => pr.not_isUnit ((ha.2.mul_left hb.2).isRelPrime hd pc)
    rw [z.mpr neither]
    apply unram.mp
    dsimp only [x]
    rw [map_div]
    ext u
    change ((A.inertia v (D.column a) u / A.inertia v (D.column b) u : Circle) : ℂ) = 1
    have eq : localClass n v (D.radicand a) = localClass n v (D.radicand b) := by
      rw [(rep.2.2.2.2 a ha).1 v bad,(rep.2.2.2.2 b hb).1 v bad,cl]
    simp only [Data.column, ray.2.2.2,eq,div_self',Circle.coe_one]
  · obtain ⟨η,ord,kernel,col⟩ := tame_columns rep tame v bad
    have ne : η ≠ 1 := fun e => by simp [e] at ord; omega
    have form : A.inertia v x = (if p ∣ a then η else 1) / (if p ∣ b then η else 1) := by
      rw [show x = D.column a / D.column b from rfl,map_div,col a ha,col b hb]
    have le : multiplicity p (A.cond x) ≤ 1 := by
      apply (ray.2.2.1 x v 1).mpr
      intro u hu
      rw [pow_one] at hu
      rw [form]
      split_ifs <;> simp [kernel u hu]
    have iff : A.inertia v x = 1 ↔ ¬p ∣ a*b := by
      rw [form,pr.dvd_mul,div_eq_one]
      have no := fun (hpa : p ∣ a) (hpb : p ∣ b) => pr.not_isUnit (cp.isRelPrime hpa hpb)
      split_ifs <;> simp_all [eq_comm]
    have eq0 := unram.symm.trans (iff.trans z.symm)
    change multiplicity p (A.cond x) = _
    omega

theorem orderFamilyLaw (rep : RayRepresentatives D) (ray : KummerArtinRay D A)
    (tame : TameUnitFormula D A) (prod : HilbertProductFormula D A) (hn : 1 < n) :
    OrderFamilyLaw n D.c (fun b => A.ideal (D.column b)) (fun b => A.cond (D.column b)) D.colour D.sign := by
  refine ⟨fun b _ => ray.1.1 _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb a ha haf
    rw [ray.2.1 _ _ ha haf, ← Circle.coe_pow, ← map_pow, Data.column, ← map_pow,
      Units.ModPow.pow_eq_one, map_one,map_one,Circle.coe_one]
  · rw [Data.colour,rep.2.2.1,QuotientGroup.mk_one]
  · intro a b ha hb hac hbc
    simp [Data.colour,rep.2.2.2.1 a b ha hb hac hbc,QuotientGroup.mk_mul]
  · intro i j
    change (↑(badProduct D.S D.hilbert (D.representative i) (D.representative j)) : ℂ)^n = 1
    apply congrArg Subtype.val (show (badProduct D.S D.hilbert _ _)^n = 1 from ?_)
    unfold badProduct
    rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro p _
    rw [← map_pow,Units.ModPow.pow_eq_one,map_one]
  · intro a b ha hb cp
    have e := prod a b ha hb cp
    have eq : badProduct D.S D.hilbert (D.radicand a) (D.radicand b) =
        badProduct D.S D.hilbert (D.representative (D.colour a)) (D.representative (D.colour b)) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [(rep.2.2.2.2 a ha).1 p hp,(rep.2.2.2.2 b hb).1 p hp]
    rw [ray.2.1 _ _ hb.1.ne_zero (coprime_conductor rep ray tame hn hb ha cp.symm),
      ray.2.1 _ _ ha.1.ne_zero (coprime_conductor rep ray tame hn ha hb cp), e, eq]
    rfl
  · intro a b ha hb cp cl
    have eq := quotient_exact rep ray tame hn ha hb cp cl
    exact ⟨_,eq ▸ ray.1.1 _,fun t ht htq hta htb => quotient_value ray.2.1 _ _ ht (eq ▸ htq) hta htb⟩

theorem residueOrderFamily [Finite H] (rep : RayRepresentatives D) (ray : KummerArtinRay D A)
    (tame : TameUnitFormula D A) (prod : HilbertProductFormula D A) (hn : 2 ≤ n)
    (roots : ∃ ζ : K, IsPrimitiveRoot ζ n) :
    IsOrderHeckeFamily n D.c (fun b => A.ideal (D.column b)) (fun b => A.cond (D.column b)) :=
  ⟨hn,roots,Colours H n,inferInstance,inferInstance,D.colour,D.sign,orderFamilyLaw rep ray tame prod hn⟩

variable {h : ℕ} {D : Data K X H (2*h)}

theorem quotientTest (rep : RayRepresentatives D) (tame : TameUnitFormula D A) :
    QuotientTest h A D.c D.column D.colour := by
  intro a b ha hb cp _ p hd
  have off : p ∉ D.S := fun bad => p.property.not_isUnit ((ha.2.mul_left hb.2).isRelPrime hd ((rep.2.1 _).mp bad))
  obtain ⟨η,ord,_,col⟩ := tame_columns rep tame p off
  rw [map_div,col a ha,col b hb]
  rcases p.property.dvd_mul.mp hd with hpa | hpb
  · have hn : ¬p.val ∣ b := fun hb => p.property.not_isUnit (cp.isRelPrime hpa hb)
    simp [hpa,hn,ord]
  · have hn : ¬p.val ∣ a := fun ha => p.property.not_isUnit (cp.isRelPrime ha hpb)
    simp [hpb,hn,ord]

/-- The ideal values agree even at the common zeros on noncoprime starred rows. -/
theorem primitive_eq_pointwise (rep : RayRepresentatives D) (ray : KummerArtinRay D A)
    (tame : TameUnitFormula D A) (hh : h ≠ 0) {a b : I} (ha : Good D.c a) (hb : Good D.c b) :
    A.ideal (D.column b ^ h) a = A.ideal (D.column b) a ^ h := by
  have pow := primitivePower ray.1 ray.2.1 ray.2.2.1 (D.column b) h
  by_cases cp : IsCoprime a b
  · exact pow.2.2 _ ha.1.ne_zero (coprime_conductor rep ray tame (by omega) ha hb cp)
  obtain ⟨p,hpa,hpb,pr⟩ : ∃ p, p ∣ a ∧ p ∣ b ∧ Prime p := by
    by_contra! he
    exact cp (coprime_of_relPrime ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors ha.1.ne_zero).mpr
      (fun {_} hp hq => he _ hp hq)))
  let v : PrimeIndex K := ⟨p,pr⟩
  have off : v ∉ D.S := fun bad => pr.not_isUnit (ha.2.isRelPrime hpa ((rep.2.1 _).mp bad))
  obtain ⟨η,ord,_,col⟩ := tame_columns rep tame v off
  have nontriv : η^h ≠ 1 := pow_ne_one_of_lt_orderOf hh (by rw [ord]; omega)
  have ram : p ∣ A.cond (D.column b^h) := by
    by_contra hn
    have e := (inertia_eq_one_iff ray.1 ray.2.2.1 v _).mpr hn
    simp [map_pow,col _ hb,show v.val ∣ b from hpb,nontriv] at e
  have zero (x : X) (hd : p ∣ A.cond x) : A.ideal x a = 0 := by
    by_contra nz
    exact pr.not_isUnit ((((ray.1.1 x).1.2.1 _).mp nz).2.isRelPrime hpa hd)
  rw [zero _ ram,zero _ (ram.trans pow.2.1),zero_pow hh]

theorem quadraticFamily [Finite H] (rep : RayRepresentatives D) (ray : KummerArtinRay D A)
    (tame : TameUnitFormula D A) (prod : HilbertProductFormula D A) (hh : h ≠ 0) :
    IsQuadraticHeckeFamily D.c (fun b => A.ideal (D.column b^h)) (fun b => A.cond (D.column b^h)) := by
  have law := orderFamilyLaw rep ray tame prod (by omega : 1 < 2*h)
  apply quadratic_of_quotientTest ray.1 ray.2.1 ray.2.2.1 hh law (quotientTest rep tame)
  intro a b ha hb cp
  rw [primitive_eq_pointwise rep ray tame hh hb ha,primitive_eq_pointwise rep ray tame hh ha hb,
    law.reciprocity _ _ ha hb cp,mul_pow]

theorem poweredSign {B₂ : Pairings K 2} (power : SymbolPowering D B₂) (i j : Colours H (2*h)) :
    D.sign i j ^ h = (badProduct D.S B₂ (D.representative i) (D.representative j) : ℂ) := by
  apply congrArg Subtype.val (show (badProduct D.S D.hilbert _ _)^h = badProduct D.S B₂ _ _ from ?_)
  unfold badProduct
  rw [← Finset.prod_pow]
  exact Finset.prod_congr rfl fun p hp => power p hp _ _

theorem rowCount_le_rayClassNumber [Finite H] :
    poweredRowCount D.c D.colour D.sign h ≤ Nat.card H := by
  let rows (j : Colours H (2*h)) (i : recurrentColours D.c D.colour) := D.sign j i.val ^ h
  have card := Set.ncard_image_le (f := rows) (s := D.colour '' {b | Good D.c b})
  rw [Set.image_image] at card
  exact card.trans ((Set.ncard_le_card _).trans
    (Nat.card_le_card_of_surjective _ (QuotientGroup.mk_surjective : Function.Surjective
      (QuotientGroup.mk : H → Colours H (2*h)))))

open General in
/-- The BGL half-power estimate over a totally imaginary number field.
Both zero-extension conventions have the same
starred matrix. Its factor L is at most the order of the supplied ray class
group. In addition to the symbol and ray-class inputs, the estimate assumes
`QuadraticHeckeSummation`, `SquareWeightSummation`, `KummerTameConductor`,
`KummerRayRealisation`, `KummerReciprocity`, `ShortIntervalPrimes`,
`Comparison.FiniteQuadraticTwists` and `Comparison.UnramifiedTwistEvaluation`. -/
theorem residueSieve [NumberField.IsTotallyComplex K] [Finite H]
    (rep : RayRepresentatives D) (art : KummerArtinRay D A)
    (tame : TameUnitFormula D A) (productLaw : HilbertProductFormula D A) (hh : h ≠ 0)
    (B : SquarePairings K) (π : ∀ v : HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ)
    {kernel : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (fe : QuadraticHeckeSummation K exists_sieveWeight.choose kernel)
    (summ : SquareWeightSummation K exists_sieveWeight.choose kernel J)
    (ht : KummerTameConductor (comparisonBadPlaces rep.1) (comparisonPrimeParameter rep.1) B.local)
    (ray : KummerRayRealisation (comparisonPrimeParameter rep.1) B π (comparisonBadPlaces rep.1))
    (recip : KummerReciprocity (comparisonPrimeParameter rep.1) B π (comparisonBadPlaces rep.1))
    (primes : ShortIntervalPrimes (badRadical (comparisonBadPlaces rep.1)))
    (twists : Comparison.FiniteQuadraticTwists (D.c * badRadical (comparisonBadPlaces rep.1)))
    (eval : Comparison.UnramifiedTwistEvaluation K) {ε : ℝ} (hε : 0 < ε) :
    let L := poweredRowCount D.c D.colour D.sign h
    L ≤ Nat.card H ∧ ∃ C ≥ (0 : ℝ), ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
      SieveBound (sieveIdeals D.c M) (sieveIdeals D.c N) (fun a b => A.ideal (D.column b^h) a)
        (C * L * (M*N)^ε * (M+N)) ∧
      SieveBound (sieveIdeals D.c M) (sieveIdeals D.c N) (fun a b => A.ideal (D.column b) a ^ h)
        (C * L * (M*N)^ε * (M+N)) := by
  obtain ⟨C,hC,bound⟩ := correctedCorollary rep.1 B π fe summ ht ray recip primes twists eval hε
  have law := orderFamilyLaw rep art tame productLaw (by omega : 1 < 2*h)
  refine ⟨rowCount_le_rayClassNumber, C,hC, fun M N hM hN => ?_⟩
  have primitive := bound A D.column D.colour D.sign h hh art.1 art.2.1 art.2.2.1 law
    (quotientTest_implies_recurrent art.1 art.2.2.1 rep.1 law (quotientTest rep tame)) M N hM hN
  exact ⟨primitive,primitive.congr fun _ ha _ hb => primitive_eq_pointwise rep art tame hh
    ((mem_cutoff (zero_le_one.trans hM)).mp ha).2 ((mem_cutoff (zero_le_one.trans hN)).mp hb).2⟩

end Masullo.QRH.MeanSquare.Residue
