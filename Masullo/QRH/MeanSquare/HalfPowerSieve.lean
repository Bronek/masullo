import Masullo.QRH.MeanSquare.HalfPowerLocal
import Masullo.QRH.MeanSquare.General.Sieve

/-! # The recurrent-prime criterion for the half-power sieve -/

noncomputable section
open Classical Ideal NumberField Filter
namespace Masullo.QRH.MeanSquare.HalfPower
open Comparison General

variable {K X G : Type} [Field K] [NumberField K] [CommGroup X] [Group G]
local notation "I" => Ideal (𝓞 K)
variable {A : RayData K X} {c : Ideal (𝓞 K)} {cl : Ideal (𝓞 K) → G} {sign : G → G → ℂ}
variable {F : Ideal (𝓞 K) → X} {h : ℕ}
local notation "χ" => (fun b => A.ideal (F b))
local notation "ψ" => (fun b => A.ideal (F b ^ h))
local notation "f" => (fun b => A.cond (F b))
local notation "d" => (fun b => A.cond (F b ^ h))

theorem coprime_prime {p a : I} (hp : Prime p) : IsCoprime p a ↔ ¬p ∣ a :=
  ⟨fun hc hd => hp.not_isUnit (hc.isRelPrime dvd_rfl hd),
    fun hn => coprime_of_relPrime (hp.irreducible.isRelPrime_iff_not_dvd.mpr hn)⟩

theorem poweredColumns (ray : RayRealisation A) (ag : UnramifiedAgreement A)
    (torsion : ∀ b, Good c b → F b ^ (2*h) = 1) : QuadraticColumns c ψ d := by
  intro b hb hc
  refine ⟨ray.1 _, fun a ha haf => ?_⟩
  have e : (F b^h)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, torsion _ ⟨hb,hc⟩]
  rw [ag _ a ha haf, ← Circle.coe_pow, ← map_pow, e, map_one, Circle.coe_one]

/-- Direct application of Definition 1 when primitive induction also preserves
the reciprocity law at restored entries. [The examples in §2, (H1)–(H2)](../../../docs/gl-sieve/local-axiom.md#eq-h1) show that
this last condition is independent of (P). -/
theorem quadratic_of_quotientTest [Finite G] (ray : RayRealisation A) (ag : UnramifiedAgreement A)
    (det : ConductorByUnits A) (hh : h ≠ 0) (law : OrderFamilyLaw (2*h) c χ f cl sign)
    (test : QuotientTest h A c F cl)
    (recip : ∀ a b, Good c a → Good c b → IsCoprime a b → ψ a b = ψ b a * sign (cl a) (cl b)^h) :
    IsQuadraticHeckeFamily c ψ d := by
  have cols := poweredColumns ray ag (fun b hb => order_pow ray ag law hb)
  apply OrderFamilyLaw.quadratic (cl := cl) (sign := fun u v => sign u v ^ h)
  refine ⟨fun b hb => (cols b hb.1 hb.2).1, fun b hb => (cols b hb.1 hb.2).2,
    law.class_one, law.class_mul, ?_, recip, ?_⟩
  · intro u v; rw [← pow_mul, Nat.mul_comm, law.sign_pow]
  · intro a b ha hb cp he
    have eq := (quotientTest_iff ray ag det hh law).mp test a b ha hb cp he
    refine ⟨A.ideal (F a^h / F b^h), eq ▸ ray.1 _, fun t ht htq hta htb => ?_⟩
    exact quotient_value ag _ _ ht (eq ▸ htq) hta htb

/-- The recurrent-prime test [§1, (R)](../../../docs/gl-sieve/local-axiom.md#eq-r). Only the inertia of a recurrent
prime's own column at that prime enters. -/
def RecurrentPrimeTest (h : ℕ) (A : RayData K X) (c : I) (F : I → X) (cl : I → G) : Prop :=
  ∀ q : PrimeIndex K, IsCoprime q.val c → cl q.val ∈ recurrentColours c cl →
    (orderOf (A.inertia q (F q.val))).factorization 2 = (2*h).factorization 2

private theorem recurrent_partner (ray : RayRealisation A) (hc : c ≠ 0) {n : ℕ}
    (law : OrderFamilyLaw n c χ f cl sign) (q p : PrimeIndex K) (hp : Good c p.val)
    (hr : cl q.val ∈ recurrentColours c cl) :
    ∃ l : PrimeIndex K, Good c l.val ∧ cl q.val = cl l.val ∧ IsCoprime q.val l.val ∧
      IsCoprime p.val l.val ∧ IsCoprime p.val (f l.val) := by
  have freq := (mem_recurrentColours_iff hc cl _).mp hr
  obtain ⟨l,he,hlc,hlq,hlp,hlf⟩ := (freq.and_eventually ((PrimeIndex.eventually_isCoprime hc).and
    ((PrimeIndex.eventually_isCoprime q.property.ne_zero).and
    ((PrimeIndex.eventually_isCoprime p.property.ne_zero).and
      (PrimeIndex.eventually_isCoprime (ray.1 (F p.val)).1.1))))).exists
  have hl : Good c l.val := ⟨l.property.irreducible.squarefree,hlc⟩
  refine ⟨l,hl,he.symm,hlq.symm,hlp.symm,?_⟩
  have nz := ((ray.1 (F p.val)).1.2.1 l.val).mpr ⟨l.property.ne_zero,hlf⟩
  refine (((ray.1 (F l.val)).1.2.1 p.val).mp ?_).2
  intro hz
  apply nz
  simpa [hz] using law.reciprocity _ _ hp hl hlp.symm

theorem quotientTest_implies_recurrent (ray : RayRealisation A) (det : ConductorByUnits A)
    (hc : c ≠ 0) (law : OrderFamilyLaw (2*h) c χ f cl sign) (test : QuotientTest h A c F cl) :
    RecurrentPrimeTest h A c F cl := by
  intro q hqc hr
  have hq : Good c q.val := ⟨q.property.irreducible.squarefree,hqc⟩
  obtain ⟨l,hl,eq,cp,_,unram⟩ := recurrent_partner ray hc law q q hq hr
  have H := test _ _ hq hl cp eq q (dvd_mul_right ..)
  have e := (inertia_eq_one_iff ray det q _).mpr ((coprime_prime q.property).mp unram)
  simpa only [map_div,e,div_one] using H

private theorem recurrent_support (ray : RayRealisation A) (ag : UnramifiedAgreement A)
    (det : ConductorByUnits A) (hc : c ≠ 0) (hh : h ≠ 0) (law : OrderFamilyLaw (2*h) c χ f cl sign)
    (test : RecurrentPrimeTest h A c F cl) (q p : PrimeIndex K)
    (hq : Good c q.val) (hp : Good c p.val) (hr : cl q.val ∈ recurrentColours c cl) :
    p.val ∣ A.cond (F q.val^h) ↔ p.val ∣ q.val := by
  by_cases eq : p = q
  · subst p
    refine iff_of_true ?_ dvd_rfl
    have e := (pow_half_ne_one_iff hh (show (A.inertia q (F q.val))^(2*h) = 1 by
      rw [← map_pow, order_pow ray ag law hq, map_one])).mpr (test q hq.2 hr)
    by_contra hn
    exact e (by rw [← map_pow]; exact (inertia_eq_one_iff ray det q _).mpr hn)
  · have nd : ¬p.val ∣ q.val := fun hd => eq (Subtype.ext ((prime_dvd_prime_iff_eq p.property q.property).mp hd))
    obtain ⟨l,hl,he,cp,hpl,hpf⟩ := recurrent_partner ray hc law q p hp hr
    have eqc := quotient_conductor ray ag law hq hl cp he
    have hn : ¬p.val ∣ A.cond (F q.val / F l.val) := by
      rw [eqc, p.property.dvd_mul]; exact not_or.mpr ⟨nd,(coprime_prime p.property).mp hpl⟩
    have e := (inertia_eq_one_iff ray det p _).mpr hn
    rw [map_div, (inertia_eq_one_iff ray det p _).mpr ((coprime_prime p.property).mp hpf), div_one] at e
    exact iff_of_false (fun hd => (inertia_eq_one_iff ray det p _).mp e
      (hd.trans (conductor_dvd_power_source ray det _ h))) nd

/-- Almost every prime avoids both inducing conductors in the reciprocity
identity with a fixed starred column. This step does not require (R). -/
private theorem eventual_powered_values (ray : RayRealisation A) (ag : UnramifiedAgreement A)
    (det : ConductorByUnits A) (hc : c ≠ 0) (law : OrderFamilyLaw (2*h) c χ f cl sign)
    {b : I} (hb : Good c b) :
    ∀ᶠ q : PrimeIndex K in cofinite, ψ q.val b ^ 2 = 1 ∧
      ψ b q.val = ψ q.val b * sign (cl b) (cl q.val)^h := by
  filter_upwards [PrimeIndex.eventually_isCoprime hc, PrimeIndex.eventually_isCoprime hb.1.ne_zero,
    PrimeIndex.eventually_isCoprime (ray.1 (F b)).1.1] with q hqc hqb hqf
  have hq : Good c q.val := ⟨q.property.irreducible.squarefree,hqc⟩
  have e := law.reciprocity b q.val hb hq hqb.symm
  have nz := ((ray.1 (F b)).1.2.1 _).mpr ⟨q.property.ne_zero,hqf⟩
  have nz' : χ q.val b ≠ 0 := fun hz => nz (by simpa [hz] using e)
  have hbf := (((ray.1 (F q.val)).1.2.1 b).mp nz').2
  have powq := (primitivePower ray ag det (F q.val) h).2.2 b hb.1.ne_zero hbf
  have powb := (primitivePower ray ag det (F b) h).2.2 q.val q.property.ne_zero hqf
  refine ⟨?_,?_⟩
  · rw [powq, ← pow_mul, Nat.mul_comm]; exact law.torsion _ hq _ hb.1.ne_zero hbf
  · simpa only [powq,powb,mul_pow] using congrArg (· ^ h) e

theorem poweredSignRow (ray : RayRealisation A) (ag : UnramifiedAgreement A)
    (det : ConductorByUnits A) (hc : c ≠ 0) (law : OrderFamilyLaw (2*h) c χ f cl sign)
    {b : I} (hb : Good c b) :
    signRow ψ b = Germ.ofFun (fun q : PrimeIndex K => sign (cl b) (cl q.val)^h) := by
  apply Germ.coe_eq.mpr
  filter_upwards [eventual_powered_values ray ag det hc law hb] with q hq
  change ψ b q.val * ψ q.val b = _
  rw [hq.2]
  linear_combination sign (cl b) (cl q.val)^h * hq.1

theorem comparison_of_recurrent [Finite G] (ray : RayRealisation A) (ag : UnramifiedAgreement A)
    (det : ConductorByUnits A) (hc : c ≠ 0) (hh : h ≠ 0) (law : OrderFamilyLaw (2*h) c χ f cl sign)
    (test : RecurrentPrimeTest h A c F cl) : RecurrentComparison c ψ d := by
  refine ⟨poweredColumns ray ag (fun _ hb => order_pow ray ag law hb), ?_,
    fun b hb => (eventual_powered_values ray ag det hc law hb).mono fun _ e => e.1, ?_⟩
  · filter_upwards [eventually_recurrent (fun q : PrimeIndex K => cl q.val), PrimeIndex.eventually_isCoprime hc]
      with q hr hqc
    intro p hp
    have e := recurrent_support ray ag det hc hh law test q p ⟨q.property.irreducible.squarefree,hqc⟩ hp
      ((mem_recurrentColours_iff hc cl _).mpr hr)
    have nz := (ray.1 (F q.val ^ h)).1.2.1 p.val
    rw [and_iff_right p.property.ne_zero,coprime_prime p.property, e, ← coprime_prime p.property] at nz
    exact not_iff_not.mp (by simpa only [not_not] using nz)
  · apply (Set.finite_range (fun i => (Germ.ofFun (fun q : PrimeIndex K => sign i (cl q.val)^h) : PrimeGerm K))).subset
    rintro _ ⟨b,hb,rfl⟩
    exact ⟨cl b,(poweredSignRow ray ag det hc law hb).symm⟩

/-- The powered row count in [§3, (H3)](../../../docs/gl-sieve/local-axiom.md#eq-h3). -/
def poweredRowCount (c : I) (cl : I → G) (sign : G → G → ℂ) (h : ℕ) : ℕ :=
  ((fun b (i : recurrentColours c cl) => sign (cl b) i.val ^ h) '' {b | Good c b}).ncard

theorem signRowCount_halfPower [Finite G] (ray : RayRealisation A) (ag : UnramifiedAgreement A)
    (det : ConductorByUnits A) (hc : c ≠ 0) (law : OrderFamilyLaw (2*h) c χ f cl sign) :
    signRowCount c ψ = poweredRowCount c cl sign h :=
  signRowCount_eq_of_germs («χ» := ψ) hc cl (fun i j => sign i j ^ h) fun _ hb => poweredSignRow ray ag det hc law hb

/-- The corrected Corollary 1.2 bounds the primitive half-powers under (R) in
[§3, (H3)](../../../docs/gl-sieve/local-axiom.md#eq-h3).
The comparison data and ε determine C before the order, class group, characters,
and sign rows of the target. For the residue family, `Residue.residueSieve`
also bounds the pointwise half-powers by their agreement on starred rows. -/
theorem correctedCorollary (hc : c ≠ 0) (B : SquarePairings K)
    (π : ∀ v : IsDedekindDomain.HeightOneSpectrum (𝓞 K), (v.adicCompletion K)ˣ)
    {H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (fe : QuadraticHeckeSummation K exists_sieveWeight.choose H)
    (summ : SquareWeightSummation K exists_sieveWeight.choose H J)
    (ht : KummerTameConductor (comparisonBadPlaces hc) (comparisonPrimeParameter hc) B.local)
    (ray : KummerRayRealisation (comparisonPrimeParameter hc) B π (comparisonBadPlaces hc))
    (recip : KummerReciprocity (comparisonPrimeParameter hc) B π (comparisonBadPlaces hc))
    (primes : ShortIntervalPrimes (badRadical (comparisonBadPlaces hc)))
    (twists : Comparison.FiniteQuadraticTwists (c * badRadical (comparisonBadPlaces hc)))
    (eval : Comparison.UnramifiedTwistEvaluation K) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ {X G : Type} [CommGroup X] [Group G] [Finite G] (A : RayData K X)
      (F : I → X) (cl : I → G) (sign : G → G → ℂ) (h : ℕ), h ≠ 0 →
      RayRealisation A → UnramifiedAgreement A → ConductorByUnits A →
      OrderFamilyLaw (2*h) c (fun b => A.ideal (F b)) (fun b => A.cond (F b)) cl sign →
      RecurrentPrimeTest h A c F cl → ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
      SieveBound (sieveIdeals c M) (sieveIdeals c N) (fun a b => A.ideal (F b ^ h) a)
        (C * poweredRowCount c cl sign h * (M*N)^ε * (M+N)) := by
  obtain ⟨C,hC,bound⟩ := numberFieldFamilySieve_recurrent B π hc fe summ ht ray recip primes twists eval hε
  refine ⟨C,hC,?_⟩
  intro X G _ _ _ A F cl sign h hh realisation agreement detection law test
  have cmp := comparison_of_recurrent realisation agreement detection hc hh law test
  simpa only [signRowCount_halfPower realisation agreement detection hc law] using bound _ _ cmp

end Masullo.QRH.MeanSquare.HalfPower
