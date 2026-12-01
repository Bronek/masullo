import Masullo.QRH.MeanSquare.FamilySignRows

/-! # The number of different twists in a squarefree cutoff -/

noncomputable section
open Classical Ideal NumberField Filter Finset
open scoped Filter

namespace Masullo.QRH.MeanSquare.Comparison

variable {K : Type} [Field K] [NumberField K]
local notation "I" => Ideal (𝓞 K)
local notation "Char" => I →*₀ ℂ

theorem eventually_recurrent {α G : Type} [Finite G] (cl : α → G) :
    ∀ᶠ q in cofinite, ∃ᶠ l in cofinite, cl l = cl q := by
  have h : ∀ᶠ q in cofinite, ∀ i, cl q = i → ∃ᶠ l in cofinite, cl l = i := by
    apply eventually_all.mpr
    intro i
    by_cases hi : ∃ᶠ l in cofinite, cl l = i
    · exact Eventually.of_forall fun _ _ => hi
    · filter_upwards [not_frequently.mp hi] with q hq using fun he => (hq he).elim
  filter_upwards [h] with q hq using hq _ rfl

private theorem eventually_prime_support (eval : UnramifiedTwistEvaluation K) {c : I} (hc : c ≠ 0)
    {χ : I → Char} {f : I → I} (hχ : IsQuadraticHeckeFamily c χ f) :
    ∀ᶠ q : PrimeIndex K in cofinite, ∀ p : PrimeIndex K, Good c p.val →
      (χ q.val p.val = 0 ↔ ¬ IsCoprime p.val q.val) := by
  obtain ⟨G, _, _, cl, sg, _, _, _, law⟩ := hχ.2
  filter_upwards [eventually_recurrent (fun q : PrimeIndex K => cl q.val), PrimeIndex.eventually_isCoprime hc]
    with q hrec hq
  exact recurrent_prime_support eval hc hχ cl sg
    (fun a b ha hb => law a b ha.1 ha.2 hb.1 hb.2) q ⟨q.property.irreducible.squarefree,hq⟩ hrec

private theorem transpose_sq {c : I} (hc : c ≠ 0) {χ : I → Char} {f : I → I}
    (hχ : IsQuadraticHeckeFamily c χ f) {b : I} (hb : Good c b) :
    ∀ᶠ q : PrimeIndex K in cofinite, χ q.val b ^ 2 = 1 := by
  obtain ⟨G, _, _, cl, sg, _, _, hs, hr⟩ := hχ.2
  filter_upwards [PrimeIndex.eventually_isCoprime hc, PrimeIndex.eventually_isCoprime hb.1.ne_zero,
    PrimeIndex.eventually_isCoprime (hχ.1 _ hb.1 hb.2).1.1.1] with q hqc hqb hqf
  have e := (hχ.1 _ hb.1 hb.2).2 q.val q.property.ne_zero hqf
  rwa [(hr _ _ hb.1 hb.2 q.property.irreducible.squarefree hqc hqb.symm).1, mul_pow, hs, mul_one] at e

/-- Target information used by the linear transfer. Reciprocity is needed only
at almost every prime, through the finite sign rows and the transpose values
in [§4, (L4)](../../../docs/gl-sieve/linear.md#eq-l4). -/
structure RecurrentComparison (c : I) (χ : I → Char) (f : I → I) : Prop where
  columns : QuadraticColumns c χ f
  support : ∀ᶠ q : PrimeIndex K in cofinite, ∀ p : PrimeIndex K, Good c p.val →
    (χ q.val p.val = 0 ↔ ¬ IsCoprime p.val q.val)
  transpose : ∀ b, Good c b → ∀ᶠ q : PrimeIndex K in cofinite, χ q.val b ^ 2 = 1
  rows : (signRow χ '' {b | Good c b}).Finite

theorem recurrentComparison_of_quadratic (eval : UnramifiedTwistEvaluation K) {c : I} (hc : c ≠ 0)
    {χ : I → Char} {f : I → I} (family : IsQuadraticHeckeFamily c χ f) :
    RecurrentComparison c χ f :=
  ⟨family.1, eventually_prime_support eval hc family, fun _ => transpose_sq hc family,
    signRows_finite hc family⟩

/-- The fixed divisor and the quotient of the two columns as a prime germ. -/
def twistKey (s : I) (χ β : I → Char) (b : I) : I × PrimeGerm K :=
  ((indexParts s b).1, values (χ b) * values (β (indexParts s b).2))

theorem reduced_good {s c b : I} (hb : Good c b) : Good (c*s) (indexParts s b).2 := by
  obtain ⟨he, _, h⟩ := indexParts_spec (m := s) hb.1
  have hg := he ▸ hb
  exact ⟨hg.1.of_mul_right,hg.2.of_mul_left_right.mul_right h⟩

private lemma card_image_of_parts {α γ ι : Type*} (F : Finset α) (key : α → γ)
    (profile : α → ι) (parts : Finset ι) (hp : ∀ b ∈ F, profile b ∈ parts)
    (he : ∀ b ∈ F, ∀ d ∈ F, profile b = profile d → key b = key d) [DecidableEq γ] :
    (F.image key).card ≤ parts.card := by
  classical
  by_cases h : Nonempty α
  · let rep (i : ι) := if hi : ∃ b ∈ F, profile b = i then hi.choose else h.some
    apply card_le_card_of_surjOn (fun i => key (rep i))
    intro y hy
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    have hex : ∃ d ∈ F, profile d = profile b := ⟨b,hb,rfl⟩
    refine ⟨profile b,hp b hb,?_⟩
    simpa only [rep,dite_eq_left hex] using he _ hex.choose_spec.1 b hb hex.choose_spec.2
  · have : F = ∅ := eq_empty_iff_forall_notMem.mpr fun a _ => h ⟨a⟩
    simp [this]

/-- One finite set of twists and one comparison family suffice at every cutoff.
The factor multiplying the target's sign row count is chosen before the target. -/
theorem card_twistKeys_recurrent {c s : I} (hc : c ≠ 0) (hs : s ≠ 0)
    (twists : FiniteQuadraticTwists (c*s)) (eval : UnramifiedTwistEvaluation K)
    {β : I → Char} {g : I → I} (hβ : IsQuadraticHeckeFamily s β g) :
    ∃ A : ℕ, ∀ (χ : I → Char) (f : I → I), RecurrentComparison c χ f →
    ∀ F : Finset I, (∀ b ∈ F, Good c b) → (F.image (twistKey s χ β)).card ≤ A * signRowCount c χ := by
  obtain ⟨T,hT⟩ := twists
  let V := T → ℤˣ
  let models := (signRows_finite hs hβ).toFinset
  refine ⟨(divisors s).card * models.card * Fintype.card V, ?_⟩
  intro χ f hχ F hF
  let rows := (hχ.rows).toFinset
  let t (b : I) := (indexParts s b).2
  let d (b : I) := (indexParts s b).1
  let profile (b : I) := (d b, signRow χ b, signRow β (t b), fun θ : T => θ.val (t b))
  let parts := (divisors s) ×ˢ rows ×ˢ models ×ˢ (univ : Finset V)
  have hθ : ∀ᶠ q : PrimeIndex K in cofinite, ∃ θ ∈ T, ∀ a, Good (c*s) a →
      χ q.val a = ((θ a : ℤ) : ℂ) * β q.val a := by
    filter_upwards [hχ.support, eventually_prime_support eval hs hβ,
      PrimeIndex.eventually_isCoprime hc,PrimeIndex.eventually_isCoprime hs] with q h₁ h₂ hqc hqs
    have sf := q.property.irreducible.squarefree
    exact hT _ _ _ _ (hχ.columns _ sf hqc).1 (hβ.1 _ sf hqs).1 (hχ.columns.values_sq ⟨sf,hqc⟩)
      (values_sq hβ ⟨sf,hqs⟩) fun p hp =>
        (h₁ p ⟨p.property.irreducible.squarefree,hp.of_mul_right_left⟩).trans
          (h₂ p ⟨p.property.irreducible.squarefree,hp.of_mul_right_right⟩).symm
  have hmem (b : I) (hb : b ∈ F) : profile b ∈ parts := by
    have hred := reduced_good (s := s) (hF b hb)
    exact mem_product.mpr ⟨mem_divisors hs (indexParts_spec (m := s) (hF _ hb).1).2.1,
      mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr ⟨b,hF b hb,rfl⟩,
      mem_product.mpr ⟨(Set.Finite.mem_toFinset _).mpr
        ⟨t b,⟨hred.1,hred.2.of_mul_right_right⟩,rfl⟩,mem_univ _⟩⟩⟩
  have hcard := card_image_of_parts F (twistKey s χ β) profile parts hmem (by
    intro b hb b' hb' he
    obtain ⟨hd,hrest⟩ := Prod.mk.inj he
    obtain ⟨hrow,hrest⟩ := Prod.mk.inj hrest
    obtain ⟨hmodel,hvals⟩ := Prod.mk.inj hrest
    refine Prod.ext hd ?_
    apply Germ.coe_eq.mpr
    filter_upwards [hθ, Germ.coe_eq.mp hrow, Germ.coe_eq.mp hmodel,
      hχ.transpose _ (hF b hb), hχ.transpose _ (hF b' hb')] with q hθq hχq hβq sqb sqb'
    obtain ⟨θ,hθT,hq⟩ := hθq
    have formula (a : I) (ha : a ∈ F) (hsq : χ q.val a ^ 2 = 1) :
        χ a q.val * β (t a) q.val =
          (χ a q.val * χ q.val a) * χ q.val (d a) * ((θ (t a) : ℤ) : ℂ) *
            (β (t a) q.val * β q.val (t a)) := by
      have hsplit : a = d a * t a := (indexParts_spec (m := s) (hF a ha).1).1
      have e : χ q.val a = χ q.val (d a) * (((θ (t a) : ℤ) : ℂ) * β q.val (t a)) := by
        conv_lhs => rw [hsplit,map_mul,hq _ (reduced_good (hF a ha))]
      linear_combination -(χ a q.val * β (t a) q.val) * hsq +
        (χ a q.val * β (t a) q.val * χ q.val a) * e
    change χ b q.val * β (t b) q.val = χ b' q.val * β (t b') q.val
    change χ b q.val * χ q.val b = χ b' q.val * χ q.val b' at hχq
    change β (t b) q.val * β q.val (t b) = β (t b') q.val * β q.val (t b') at hβq
    have ev : θ (t b) = θ (t b') := congrFun hvals ⟨θ,hθT⟩
    rw [formula b hb sqb,formula b' hb' sqb',hχq,hβq,hd,ev])
  have hrc : rows.card = signRowCount c χ := (Set.ncard_eq_toFinset_card _ _).symm
  simpa only [parts,card_product,card_univ,hrc, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hcard

theorem card_twistKeys_linear {c s : I} (hc : c ≠ 0) (hs : s ≠ 0)
    (twists : FiniteQuadraticTwists (c*s)) (eval : UnramifiedTwistEvaluation K)
    {β : I → Char} {g : I → I} (hβ : IsQuadraticHeckeFamily s β g) :
    ∃ A : ℕ, ∀ (χ : I → Char) (f : I → I), IsQuadraticHeckeFamily c χ f →
    ∀ F : Finset I, (∀ b ∈ F, Good c b) → (F.image (twistKey s χ β)).card ≤ A * signRowCount c χ :=
  (card_twistKeys_recurrent hc hs twists eval hβ).imp fun _ h χ f family =>
    h χ f (recurrentComparison_of_quadratic eval hc family)

end Masullo.QRH.MeanSquare.Comparison
