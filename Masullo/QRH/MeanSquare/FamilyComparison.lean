import Masullo.QRH.MeanSquare.Sieve
import Mathlib.Order.Filter.Germ.Basic

/-! # Comparing primitive quadratic families on primes

A germ records values at all but finitely many primes. Definition 1 gives a finite
set of possible quotients between any two families for the same modulus. Constants
in this argument may depend on both families. -/

open Ideal NumberField Filter
open scoped Filter

noncomputable section
namespace Masullo.QRH.MeanSquare.Comparison

variable {K : Type} [Field K] [NumberField K]
local notation "I" => Ideal (𝓞 K)
local notation "Char" => I →*₀ ℂ

abbrev PrimeIndex (K : Type) [Field K] [NumberField K] := {p : Ideal (𝓞 K) // Prime p}
abbrev PrimeGerm (K : Type) [Field K] [NumberField K] := Germ (cofinite : Filter (PrimeIndex K)) ℂ

def values (χ : Char) : PrimeGerm K := Germ.ofFun (fun p : PrimeIndex K => χ p.val)

variable (K) in
/-- The squarefree-conductor consequence of J. S. Milne, *Class Field Theory*, v4.03,
Ch. V, Theorem 1.7, pp. 150–151. On each residue-field unit group there is at most
one nontrivial quadratic character. Exact squarefree conductor specifies this
restriction at every prime. The product therefore factors through the ordinary
ideal class group, which is finite. Ray characters are determined by values outside
any finite set of primes: the approximation argument of Ch. V, Prop. 1.6, p. 150,
applied with the additional primes gives an ideal in each ray class avoiding them. -/
def SquarefreeConductorQuotients : Prop :=
  ∃ T : Finset (PrimeGerm K), ∀ (f : I) (χ ψ : Char), Squarefree f →
    IsPrimitiveRayCharacter f χ → IsPrimitiveRayCharacter f ψ →
    values χ ^ 2 = 1 → values ψ ^ 2 = 1 → values χ * values ψ ∈ T

variable (K) in
/-- J. S. Milne, *Class Field Theory*, v4.03, Ch. V, Propositions 4.6–4.7,
pp. 173–174, and the conductor description on p. 158. Equality away from
finitely many primes identifies the ray characters at a common modulus: by the
approximation argument of Ch. V, Prop. 1.6, p. 150, each ray class contains an
integral representative avoiding those primes. The idèle description then identifies
the corresponding idèle characters. At a prime where the last
two factors are unramified, the first and second characters have identical inertia.
If ramified, both ideal values are zero. Otherwise multiplication is evaluation on
a uniformizer. Multiplicativity gives the formula on integral ideals. -/
def UnramifiedTwistEvaluation : Prop :=
  ∀ (x y u v : Char) (fx fy fu fv : I),
    IsPrimitiveRayCharacter fx x → IsPrimitiveRayCharacter fy y →
    IsPrimitiveRayCharacter fu u → IsPrimitiveRayCharacter fv v →
    values x = values y * values u * values v →
    ∀ a : I, IsCoprime a (fu * fv) → x a = y a * u a * v a

def Good (c a : I) : Prop := Squarefree a ∧ IsCoprime a c

theorem coprime_of_relPrime {a b : I} (h : IsRelPrime a b) : IsCoprime a b :=
  Ideal.isCoprime_iff_gcd.mpr (by simpa using gcd_isUnit_iff_isRelPrime.mpr h)

/-- Divisors of a nonzero ideal, enumerated inside its norm cutoff. -/
def divisors (P : I) : Finset I := open Classical in
  (Ring.HasFiniteQuotients.finite_absNorm_le (absNorm P)).toFinset.filter (· ∣ P)

lemma mem_divisors {P d : I} (hP : P ≠ 0) (hd : d ∣ P) : d ∈ divisors P := by
  classical
  exact Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hP)) (map_dvd absNorm hd)), hd⟩

lemma PrimeIndex.eventually_isCoprime {P : I} (hP : P ≠ 0) :
    ∀ᶠ p : PrimeIndex K in cofinite, IsCoprime p.val P := by
  classical
  apply Filter.mem_cofinite.mpr
  apply ((divisors P).finite_toSet.preimage Subtype.val_injective.injOn).subset
  intro p hp
  apply mem_divisors hP
  by_contra h
  exact hp (coprime_of_relPrime (p.property.irreducible.isRelPrime_iff_not_dvd.mpr h))

/-- Split a squarefree ideal into a divisor of P and an ideal prime to P. -/
theorem split_squarefree (P : I) {b : I} (hb : Squarefree b) :
    ∃ d t : I, b = d*t ∧ d ∣ P ∧ IsCoprime t P := by
  let d := gcd b P
  obtain ⟨t, ht⟩ := gcd_dvd_left b P
  obtain ⟨u, hu⟩ := gcd_dvd_right b P
  have hd : d ≠ 0 := left_ne_zero_of_mul (ht ▸ hb.ne_zero)
  have hg := gcd_mul_left d t u
  rw [← ht, ← hu, normalize_eq] at hg
  have htu := Ideal.isCoprime_iff_gcd.mpr ((mul_eq_left₀ hd).mp hg.symm)
  have hdt := coprime_of_relPrime (squarefree_mul_iff.mp (ht ▸ hb)).1
  exact ⟨d, t, ht, gcd_dvd_right _ _, hu ▸ hdt.symm.mul_right htu⟩

theorem dvd_of_prime_support {r t : I} (hr : Squarefree r)
    (h : ∀ p : I, Prime p → p ∣ r → p ∣ t) : r ∣ t := by
  obtain ⟨e,w,he,het,hwt⟩ := split_squarefree t hr
  have hw : IsUnit w := by
    by_contra hu
    obtain ⟨p,hp,hpw⟩ := WfDvdMonoid.exists_irreducible_factor hu (right_ne_zero_of_mul (he ▸ hr.ne_zero))
    have hpt := h p hp.prime (hpw.trans ⟨e,he.trans (mul_comm ..)⟩)
    exact hp.not_isUnit (isCoprime_self.mp ((hwt.of_isCoprime_of_dvd_left hpw).of_isCoprime_of_dvd_right hpt))
  simpa [he,Ideal.isUnit_iff.mp hw] using het

/-- Single-column primitivity and order, common to both transfer theorems. -/
def QuadraticColumns (c : I) (χ : I → Char) (f : I → I) : Prop :=
  ∀ a, Squarefree a → IsCoprime a c → IsPrimitiveRayCharacter (f a) (χ a) ∧
    ∀ b, b ≠ 0 → IsCoprime b (f a) → χ a b ^ 2 = 1

lemma QuadraticColumns.values_sq {χ : I → Char} {c : I} {f : I → I} (h : QuadraticColumns c χ f)
    {a : I} (ha : Good c a) : values (χ a)^2 = 1 := by
  obtain ⟨hp, hs⟩ := h a ha.1 ha.2
  apply (Germ.coe_eq (f := fun p : PrimeIndex K => χ a p.val ^ 2) (g := fun _ => 1)).mpr
  filter_upwards [PrimeIndex.eventually_isCoprime hp.1.1] with p hpc
  exact hs _ p.property.ne_zero hpc

lemma values_sq {χ : I → Char} {c : I} {f : I → I} (h : IsQuadraticHeckeFamily c χ f)
    {a : I} (ha : Good c a) : values (χ a)^2 = 1 :=
  QuadraticColumns.values_sq h.1 ha

lemma values_primitive_product {χ : I → Char} {c : I} {f : I → I}
    (h : IsQuadraticHeckeFamily c χ f) {a b : I} (ha : Good c a) (hb : Good c b)
    {ψ : Char} (he : ∀ d, d ≠ 0 → IsCoprime d (a*b) → IsCoprime d (f a) →
      IsCoprime d (f b) → ψ d = χ a d * star (χ b d)) :
    values ψ = values (χ a) * values (χ b) := by
  apply (Germ.coe_eq (f := fun p : PrimeIndex K => ψ p.val)
    (g := fun p => χ a p.val * χ b p.val)).mpr
  filter_upwards [PrimeIndex.eventually_isCoprime (mul_ne_zero ha.1.ne_zero hb.1.ne_zero),
    PrimeIndex.eventually_isCoprime (h.1 _ ha.1 ha.2).1.1.1,
    PrimeIndex.eventually_isCoprime (h.1 _ hb.1 hb.2).1.1.1] with p hp hpa hpb
  rw [he _ p.property.ne_zero hp hpa hpb]
  rcases sq_eq_one_iff.mp ((h.1 _ hb.1 hb.2).2 _ p.property.ne_zero hpb) with e | e <;> simp [e]

/-- The reciprocity signs for a composite and its two factors. -/
private def signGerm {G : Type} (cl : I → G) (sign : G → G → ℂ) (i j k : G) : PrimeGerm K :=
  Germ.ofFun fun p : PrimeIndex K => sign i (cl p.val) * sign j (cl p.val) * sign k (cl p.val)

private theorem composite {χ : I → Char} {c u v : I} (hc : c ≠ 0)
    (hu : Good c u) (hv : Good c v) (huv : Good c (u*v))
    {G : Type} (cl : I → G) (sign : G → G → ℂ) (hs : ∀ i j, sign i j ^ 2 = 1)
    (hr : ∀ a b, Good c a → Good c b → IsCoprime a b → χ a b = χ b a * sign (cl a) (cl b)) :
    values (χ (u*v)) = values (χ u) * values (χ v) *
      signGerm cl sign (cl (u*v)) (cl u) (cl v) := by
  apply (Germ.coe_eq (f := fun p : PrimeIndex K => χ (u*v) p.val)
    (g := fun p => χ u p.val * χ v p.val *
      (sign (cl (u*v)) (cl p.val) * sign (cl u) (cl p.val) * sign (cl v) (cl p.val)))).mpr
  filter_upwards [PrimeIndex.eventually_isCoprime hc, PrimeIndex.eventually_isCoprime huv.1.ne_zero] with p hpc hp
  have hpg : Good c p.val := ⟨p.property.irreducible.squarefree, hpc⟩
  rw [hr _ _ huv hpg hp.symm, hr _ _ hu hpg hp.of_mul_right_left.symm,
    hr _ _ hv hpg hp.of_mul_right_right.symm, map_mul]
  calc _ = (χ p.val u * χ p.val v * sign (cl (u*v)) (cl p.val)) *
        ((sign (cl u) (cl p.val))^2 * (sign (cl v) (cl p.val))^2) := by rw [hs, hs]; ring
       _ = _ := by ring

private lemma representatives {α β : Type*} (s : Set α) (key : α → β)
    (h : (key '' s).Finite) :
    ∃ R : Finset α, (∀ a ∈ R, a ∈ s) ∧ ∀ a ∈ s, ∃ d ∈ R, key d = key a := by
  classical
  choose rep hmem heq using (fun y : key '' s => y.property)
  let R := h.toFinset.attach.image (fun y => rep ⟨y.val, (Set.Finite.mem_toFinset h).mp y.property⟩)
  refine ⟨R, ?_, ?_⟩
  · intro a ha
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ha
    exact hmem _
  · intro a ha
    have hy : key a ∈ key '' s := ⟨a, ha, rfl⟩
    let y : h.toFinset := ⟨key a, (Set.Finite.mem_toFinset h).mpr hy⟩
    exact ⟨rep ⟨key a, hy⟩, Finset.mem_image.mpr ⟨y, Finset.mem_attach .., rfl⟩, heq _⟩

/-- Between two Definition 1 families the prime-value quotient takes only finitely
many values as a germ. One actual column represents each quotient. -/
theorem finiteQuotientRepresentatives (tame : SquarefreeConductorQuotients K)
    {c : I} (hc : c ≠ 0) {χ β : I → Char} {f g : I → I}
    (hχ : IsQuadraticHeckeFamily c χ f) (hβ : IsQuadraticHeckeFamily c β g) :
    ∃ R : Finset I, (∀ a ∈ R, Good c a) ∧ ∀ b, Good c b → ∃ d ∈ R,
      values (χ d) * values (β d) = values (χ b) * values (β b) := by
  classical
  let ratio (b : I) := values (χ b) * values (β b)
  apply representatives {b | Good c b} ratio
  obtain ⟨G, _, _, cl, sign, _, _, hs, hr⟩ := hχ.2
  obtain ⟨H, _, _, cl', sign', _, _, hs', hr'⟩ := hβ.2
  let key (a : I) := (cl a, cl' a)
  obtain ⟨A, hA, hrep⟩ := representatives {b | Good c b} key (Set.toFinite _)
  let P : I := ∏ d ∈ A, d
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun d hd => (hA d hd).1.ne_zero
  obtain ⟨T, hT⟩ := tame
  have rough_rep (t : I) (ht : Good c t) (hcp : IsCoprime t P) :
      ∃ d ∈ A, ∃ τ ∈ T, ratio t = τ * ratio d := by
    obtain ⟨d, hd, he⟩ := hrep t ht
    have hgd := hA d hd
    have htd := hcp.of_isCoprime_of_dvd_right (Finset.dvd_prod_of_mem id hd)
    obtain ⟨x, hx, hex⟩ := (hr t d ht.1 ht.2 hgd.1 hgd.2 htd).2 (congrArg Prod.fst he.symm)
    obtain ⟨y, hy, hey⟩ := (hr' t d ht.1 ht.2 hgd.1 hgd.2 htd).2 (congrArg Prod.snd he.symm)
    have ex := values_primitive_product hχ ht hgd hex
    have ey := values_primitive_product hβ ht hgd hey
    have sqx : values x ^ 2 = 1 := by rw [ex, mul_pow, values_sq hχ ht, values_sq hχ hgd, one_mul]
    have sqy : values y ^ 2 = 1 := by rw [ey, mul_pow, values_sq hβ ht, values_sq hβ hgd, one_mul]
    refine ⟨d, hd, _, hT _ _ _ (squarefree_mul_iff.mpr ⟨htd.isRelPrime, ht.1, hgd.1⟩)
      hx hy sqx sqy, ?_⟩
    rw [ex, ey]
    dsimp only [ratio]
    calc _ = (values (χ t) * values (β t)) * (values (χ d)^2 * values (β d)^2) := by
              rw [values_sq hχ hgd, values_sq hβ hgd]; simp
         _ = _ := by ring
  let candidates (z : (divisors P) × A × T × (G × G × G) × (H × H × H)) :=
    ratio z.1.val * (z.2.2.1.val * ratio z.2.1.val) *
      (signGerm cl sign z.2.2.2.1.1 z.2.2.2.1.2.1 z.2.2.2.1.2.2 *
       signGerm cl' sign' z.2.2.2.2.1 z.2.2.2.2.2.1 z.2.2.2.2.2.2)
  apply (Set.finite_range candidates).subset
  rintro _ ⟨b, hb, rfl⟩
  obtain ⟨s, t, hst, hsP, htP⟩ := split_squarefree P hb.1
  have hstg : Good c (s*t) := hst ▸ hb
  have hsg : Good c s := ⟨hstg.1.of_mul_left, hstg.2.of_mul_left_left⟩
  have htg : Good c t := ⟨hstg.1.of_mul_right, hstg.2.of_mul_left_right⟩
  obtain ⟨d, hd, τ, hτ, he⟩ := rough_rep t htg htP
  have ex := composite (χ := χ) hc hsg htg hstg cl sign hs
    (fun a b ha hb hab => (hr a b ha.1 ha.2 hb.1 hb.2 hab).1)
  have ey := composite (χ := β) hc hsg htg hstg cl' sign' hs'
    (fun a b ha hb hab => (hr' a b ha.1 ha.2 hb.1 hb.2 hab).1)
  refine ⟨⟨⟨s, mem_divisors hP hsP⟩, ⟨d, hd⟩, ⟨τ, hτ⟩, (cl b, cl s, cl t),
    (cl' b, cl' s, cl' t)⟩, ?_⟩
  dsimp only [candidates]
  rw [← he, hst]
  dsimp only [ratio]
  rw [ex, ey]
  ring

/-- Split an index at the primes of another modulus. -/
def indexParts (m b : I) : I × I := open Classical in
  if h : Squarefree b then
    ((split_squarefree m h).choose, (split_squarefree m h).choose_spec.choose)
  else (1, b)

lemma indexParts_spec {m b : I} (h : Squarefree b) :
    b = (indexParts m b).1 * (indexParts m b).2 ∧ (indexParts m b).1 ∣ m ∧
      IsCoprime (indexParts m b).2 m := by
  simpa only [indexParts, dite_eq_left h] using (split_squarefree m h).choose_spec.choose_spec

omit [NumberField K] in
lemma restrict_family {χ : I → Char} {c m : I} {f : I → I} (hc : c ∣ m)
    (h : IsQuadraticHeckeFamily c χ f) : IsQuadraticHeckeFamily m χ f := by
  obtain ⟨hp, G, hG, hfin, cl, sg, h1, hm, hs, hr⟩ := h
  have sub (a : I) (ha : IsCoprime a m) := ha.of_isCoprime_of_dvd_right hc
  exact ⟨fun a ha h => hp a ha (sub _ h), G, hG, hfin, cl, sg, h1,
    fun a b ha hb h1 h2 => hm a b ha hb (sub _ h1) (sub _ h2), hs,
    fun a b ha h1 hb h2 => hr a b ha (sub _ h1) hb (sub _ h2)⟩

/-- With different moduli, compare b to the part t of b prime to the comparison
modulus m. Within each part of the partition, b/t and the character quotient are fixed. -/
theorem representativesAcrossModuli (tame : SquarefreeConductorQuotients K)
    {c m : I} (hc : c ≠ 0) (hm : m ≠ 0) {χ β : I → Char} {f g : I → I}
    (hχ : IsQuadraticHeckeFamily c χ f) (hβ : IsQuadraticHeckeFamily m β g) :
    ∃ R : Finset I, (∀ d ∈ R, Good c d) ∧ ∀ b, Good c b → ∃ d ∈ R,
      (indexParts m b).1 = (indexParts m d).1 ∧
      values (χ d) * values (β (indexParts m d).2) = values (χ b) * values (β (indexParts m b).2) := by
  classical
  let key (b : I) := ((indexParts m b).1, values (χ b) * values (β (indexParts m b).2))
  suffices hk : (key '' {b | Good c b}).Finite by
    obtain ⟨R, hR, hrep⟩ := representatives _ key hk
    refine ⟨R, hR, fun b hb => ?_⟩
    obtain ⟨d, hd, he⟩ := hrep b hb
    exact ⟨d, hd, (congrArg (Prod.fst (α := I) (β := PrimeGerm K)) he).symm,
      congrArg (Prod.snd (α := I) (β := PrimeGerm K)) he⟩
  obtain ⟨A, _, hA⟩ := finiteQuotientRepresentatives tame (mul_ne_zero hc hm)
    (restrict_family (dvd_mul_right c m) hχ) (restrict_family (dvd_mul_left m c) hβ)
  obtain ⟨G, _, _, cl, sign, _, _, hs, hr⟩ := hχ.2
  let candidate (z : (divisors m) × A × G × G × G) :=
    (z.1.val, values (χ z.1.val) * (values (χ z.2.1.val) * values (β z.2.1.val)) *
      signGerm cl sign z.2.2.1 z.2.2.2.1 z.2.2.2.2)
  apply (Set.finite_range candidate).subset
  rintro _ ⟨b, hb, rfl⟩
  let s := (indexParts m b).1
  let t := (indexParts m b).2
  obtain ⟨hbt, hd, htm⟩ := indexParts_spec (m := m) hb.1
  have he : b = s*t := hbt
  have hp : Good c (s*t) := he ▸ hb
  have hsg : Good c s := ⟨hp.1.of_mul_left, hp.2.of_mul_left_left⟩
  have htg : Good c t := ⟨hp.1.of_mul_right, hp.2.of_mul_left_right⟩
  obtain ⟨d, hdA, hratio⟩ := hA t ⟨htg.1, htg.2.mul_right htm⟩
  have hx := composite (χ := χ) hc hsg htg hp cl sign hs
    (fun a b ha hb hab => (hr a b ha.1 ha.2 hb.1 hb.2 hab).1)
  refine ⟨⟨⟨s, mem_divisors hm hd⟩, ⟨d, hdA⟩, cl b, cl s, cl t⟩, ?_⟩
  refine Prod.ext ?_ ?_
  · rfl
  change values (χ s) * (values (χ d) * values (β d)) * signGerm cl sign (cl b) (cl s) (cl t) =
    values (χ b) * values (β t)
  rw [hratio]
  calc _ = (values (χ s) * values (χ t) * signGerm cl sign (cl b) (cl s) (cl t)) * values (β t) := by ring
       _ = _ := by congr 1; simpa only [← he] using hx.symm

end Masullo.QRH.MeanSquare.Comparison
