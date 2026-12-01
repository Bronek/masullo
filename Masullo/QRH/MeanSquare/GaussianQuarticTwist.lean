import Masullo.QRH.MeanSquare.HalfPowerCounterexample
import Masullo.QRH.MeanSquare.ResidueHalfPower

/-! # The exact-order quartic counterexample at (16) -/

noncomputable section
open Classical Ideal NumberField Filter
namespace Masullo.QRH.MeanSquare.HalfPower
open Comparison General Residue

local notation "K" => CyclotomicField 4 ℚ
local notation "I" => Ideal (𝓞 K)
variable {X H : Type} [CommGroup X] [CommGroup H]

/-- Derived cyclotomic Artin data over ℚ(i). Milne, *Algebraic Number Theory*,
§8, (8.15) and Example 8.18, pp. 142–143. In ℚ(ζ₁₆)/ℚ(i) the
Frobenius acts by the absolute norm modulo 16. The character sending 5 to i
in ⟨5⟩ takes the value i at (2+i), whose norm is 5. Generators congruent to
one modulo 16 have norm congruent to one modulo 16, so the character factors
through the ray group at (16). -/
def CyclotomicQuartic (A : RayData K X) (r : I → H) (ω : X) : Prop :=
  ω^4 = 1 ∧ A.cond ω ∣ span {(16 : 𝓞 K)} ∧
  (∃ a : I, (A.lift a ω : ℂ) = Complex.I) ∧
  ∃ ρ : H →* Circle, (∀ i, ρ i ^ 4 = 1) ∧ ∀ a : I, a ≠ 0 →
    IsCoprime a (span {(16 : 𝓞 K)}) → A.lift a ω = ρ (r a)

private theorem coprime_product {k Y : Type} [Field k] [NumberField k] [CommGroup Y]
    {A : RayData k Y} (ray : RayRealisation A) (det : ConductorByUnits A)
    {a : Ideal (𝓞 k)} (ha : a ≠ 0) {x y : Y}
    (hx : IsCoprime a (A.cond x)) (hy : IsCoprime a (A.cond y)) : IsCoprime a (A.cond (x*y)) := by
  apply coprime_of_relPrime ((UniqueFactorizationMonoid.isRelPrime_iff_no_prime_factors ha).mpr ?_)
  intro p hpa hpf pr
  let v : PrimeIndex k := ⟨p,pr⟩
  apply (inertia_eq_one_iff ray det v _).mp _ hpf
  rw [map_mul, (inertia_eq_one_iff ray det v x).mpr (fun hd => pr.not_isUnit (hx.isRelPrime hpa hd)),
    (inertia_eq_one_iff ray det v y).mpr (fun hd => pr.not_isUnit (hy.isRelPrime hpa hd)),one_mul]

private theorem constant_not_quadratic {A : RayData K X} (ray : RayRealisation A)
    (ag : UnramifiedAgreement A) {c : I} (count : ShortIntervalPrimes c) (x : X) :
    ¬ IsQuadraticHeckeFamily c (fun _ => A.ideal x) (fun _ => A.cond x) := by
  intro family
  obtain ⟨G,_,_,cl,sg,ho,hm,hs,hl⟩ := family.2
  have law : OrderFamilyLaw 2 c (fun _ => A.ideal x) (fun _ => A.cond x) cl sg :=
    ⟨fun b hb => (family.1 b hb.1 hb.2).1, fun b hb => (family.1 b hb.1 hb.2).2,
      ho,hm,hs, fun a b ha hb h => (hl a b ha.1 ha.2 hb.1 hb.2 h).1,
      fun a b ha hb h => (hl a b ha.1 ha.2 hb.1 hb.2 h).2⟩
  obtain ⟨a,b,pa,ha,hb,cp,he⟩ := exists_equal_prime_colours count cl
  have eq := quotient_conductor (F := fun _ => x) ray ag law ha hb cp he
  rw [div_self'] at eq
  have germ : values (1 : I →*₀ ℂ) = values (A.ideal 1) := by
    rw [values_one]
    apply Germ.coe_eq.mpr
    filter_upwards [PrimeIndex.eventually_isCoprime (ray.1 1).1.1] with q hq
    simpa only [map_one, Circle.coe_one] using (ag 1 q.val q.property.ne_zero hq).symm
  have one := ray.2.2 1 1 1 primitive_one germ
  exact pa.not_isUnit (isUnit_of_mul_isUnit_left (one.trans eq ▸ isUnit_one))

/-- Over ℚ(i), twist a quadratic residue family by the norm character modulo 16.
Every column has exact order four and the common primitive square is nontrivial.
Both versions of GL Corollary 1.2 fail for the single fixed twisted family
by [§2, (C2)](../../../docs/gl-sieve/cor12.md#eq-c2). -/
theorem gaussianQuarticTwist [Finite H] {D : Data K X H 2} {A : RayData K X} {ω : X}
    (modulus : D.c = span {(16 : 𝓞 K)}) (rep : RayRepresentatives D) (art : KummerArtinRay D A)
    (tame : TameUnitFormula D A) (prod : HilbertProductFormula D A)
    (cycl : CyclotomicQuartic A D.rayClass ω) (count : ShortIntervalPrimes D.c) :
    let F := fun b => D.column b * ω
    IsOrderHeckeFamily 4 D.c (fun b => A.ideal (F b)) (fun b => A.cond (F b)) ∧
    (∀ b, Good D.c b → orderOf (F b) = 4) ∧ ω^2 ≠ 1 ∧
    IsPrimitiveHalfPower 2 D.c (fun b => A.ideal (F b)) (fun b => A.cond (F b))
      (fun _ => A.ideal (ω^2)) (fun _ => A.cond (ω^2)) ∧
    ¬ IsQuadraticHeckeFamily D.c (fun _ => A.ideal (ω^2)) (fun _ => A.cond (ω^2)) ∧
    FailsQuarterSieve D.c (fun a _ => A.ideal (ω^2) a) ∧
    FailsQuarterSieve D.c (fun a b => A.ideal (F b) a ^ 2) := by
  dsimp only
  obtain ⟨quartic,hd,⟨a,ha⟩,ρ,ρfour,ρeval⟩ := cycl
  rw [← modulus] at hd ρeval
  have nontriv : ω^2 ≠ 1 := by
    intro he
    have e := congrArg (fun x : X => (A.lift a x : ℂ)) he
    norm_num [map_pow,ha] at e
  have law := orderFamilyLaw rep art tame prod (by decide : 1 < 2)
  have sq (b : I) : (D.column b * ω)^2 = ω^2 := by
    simp only [mul_pow,Data.column,← map_pow,Units.ModPow.pow_eq_one,map_one,one_mul]
  have four (b : I) : (D.column b * ω)^4 = 1 := by
    exact (pow_mul (D.column b * ω) 2 2).trans ((congrArg (· ^ 2) (sq b)).trans
      ((pow_mul ω 2 2).symm.trans quartic))
  have exactOrder (b : I) : orderOf (D.column b * ω) = 4 :=
    orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa [sq] using nontriv) (four b)
  have onGood {a b : I} (ha : Good D.c a) (hb : Good D.c b) (cp : IsCoprime a b) :
      A.ideal (D.column b * ω) a = A.ideal (D.column b) a * (ρ (D.rayClass a) : ℂ) := by
    have h1 := coprime_conductor rep art tame (by decide : 1 < 2) ha hb cp
    rw [art.2.1 _ _ ha.1.ne_zero (coprime_product art.1 art.2.2.1 ha.1.ne_zero h1
      (ha.2.of_isCoprime_of_dvd_right hd)), map_mul,Circle.coe_mul,
      ← art.2.1 _ _ ha.1.ne_zero h1,ρeval _ ha.1.ne_zero ha.2]
  have ωnorm {a : I} (ha : Good D.c a) : ‖A.ideal (ω^2) a‖ = 1 := by
    rw [art.2.1 _ _ ha.1.ne_zero (ha.2.of_isCoprime_of_dvd_right
      ((conductor_dvd_power_source art.1 art.2.2.1 ω 2).trans hd)),Circle.norm_coe]
  refine ⟨?_,fun b _ => exactOrder b,nontriv,?_,constant_not_quadratic art.1 art.2.1 count _,?_⟩
  · let : IsCyclotomicExtension {4} ℚ K := CyclotomicField.isCyclotomicExtension 4 ℚ
    let sg (i j : H) := D.sign (QuotientGroup.mk i) (QuotientGroup.mk j) * ((ρ j / ρ i : Circle) : ℂ)
    refine ⟨by decide, ⟨_, IsCyclotomicExtension.zeta_spec 4 ℚ K⟩,H,inferInstance,inferInstance,
      D.rayClass,sg,fun _ _ => art.1.1 _,?_,rep.2.2.1,rep.2.2.2.1,?_,?_,?_⟩
    · intro b _ a ha haf
      rw [art.2.1 _ _ ha haf,← Circle.coe_pow,← map_pow,four,map_one,Circle.coe_one]
    · intro i j
      have s4 : D.sign (QuotientGroup.mk i) (QuotientGroup.mk j) ^ 4 = 1 := by
        exact (pow_mul _ 2 2).trans (by rw [law.sign_pow,one_pow])
      simp only [sg,mul_pow,s4,one_mul,← Circle.coe_pow,div_pow,ρfour,div_one,Circle.coe_one]
    · intro a b ha hb cp
      rw [onGood hb ha cp.symm,onGood ha hb cp,law.reciprocity _ _ ha hb cp]
      dsimp only [sg,Data.colour,Circle.coe_div]
      field_simp
    · intro a b ha hb cp he
      have eq : A.cond ((D.column a * ω)/(D.column b * ω)) = a*b := by
        rw [mul_div_mul_right_eq_div]
        exact quotient_conductor art.1 art.2.1 law ha hb cp (congrArg QuotientGroup.mk he)
      exact ⟨_, eq ▸ art.1.1 _, fun t ht hq hta htb => quotient_value art.2.1 _ _ ht (eq ▸ hq) hta htb⟩
  · intro b _
    simpa only [sq] using primitivePower art.1 art.2.1 art.2.2.1 (D.column b*ω) 2
  · have unit (a : I) (pa : Prime a) (hc : IsCoprime a D.c) := ωnorm ⟨pa.irreducible.squarefree,hc⟩
    constructor
    · exact no_sieve_of_common_prime_rows count _ (fun _ _ _ _ _ _ _ => rfl) unit
    · apply no_sieve_of_common_prime_rows count _ _ unit
      intro a b pa pb hac hbc ne
      have cp := (coprime_prime pa).mpr (fun d => ne ((prime_dvd_prime_iff_eq pa pb).mp d))
      have h1 := coprime_conductor rep art tame (by decide : 1 < 2)
        ⟨pa.irreducible.squarefree,hac⟩ ⟨pb.irreducible.squarefree,hbc⟩ cp
      have h2 := coprime_product art.1 art.2.2.1 pa.ne_zero h1 (hac.of_isCoprime_of_dvd_right hd)
      simpa only [sq] using ((primitivePower art.1 art.2.1 art.2.2.1 (D.column b*ω) 2).2.2 a pa.ne_zero h2).symm

end Masullo.QRH.MeanSquare.HalfPower
