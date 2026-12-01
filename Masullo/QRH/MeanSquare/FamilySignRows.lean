import Masullo.QRH.MeanSquare.FamilyComparison

/-! # Reciprocity signs on recurrent prime colours -/

noncomputable section
open Classical Ideal NumberField Filter
open scoped Filter

namespace Masullo.QRH.MeanSquare.Comparison

variable {K : Type} [Field K] [NumberField K]
local notation "I" => Ideal (𝓞 K)
local notation "Char" => I →*₀ ℂ

/-- The sign seen by almost every prime column. -/
def signRow (χ : I → Char) (b : I) : PrimeGerm K :=
  Germ.ofFun fun q : PrimeIndex K => χ b q.val * χ q.val b

/-- The number of distinct prime germs of starred columns. For a Definition 1 family,
`signRowCount_eq_recurrentRows` identifies this with the number of sign rows on recurrent colours in
[§1, (L2)](../../../docs/gl-sieve/linear.md#eq-l2). -/
def signRowCount (c : I) (χ : I → Char) : ℕ := ((signRow χ) '' {b | Good c b}).ncard

theorem signRow_eq {χ : I → Char} {c : I} {f : I → I} (hc : c ≠ 0)
    (hχ : IsQuadraticHeckeFamily c χ f) {G : Type} (cl : I → G) (sg : G → G → ℂ)
    (hs : ∀ i j, sg i j ^ 2 = 1)
    (hr : ∀ b q, Good c b → Good c q → IsCoprime b q → χ b q = χ q b * sg (cl b) (cl q))
    {b : I} (hb : Good c b) :
    signRow χ b = Germ.ofFun (fun q : PrimeIndex K => sg (cl b) (cl q.val)) := by
  apply Germ.coe_eq.mpr
  filter_upwards [PrimeIndex.eventually_isCoprime hc, PrimeIndex.eventually_isCoprime hb.1.ne_zero,
    PrimeIndex.eventually_isCoprime (hχ.1 b hb.1 hb.2).1.1.1] with q hqc hqb hqf
  have e := hr b q.val hb ⟨q.property.irreducible.squarefree,hqc⟩ hqb.symm
  have hsq := (hχ.1 b hb.1 hb.2).2 q.val q.property.ne_zero hqf
  change χ b q.val * χ q.val b = _
  rw [e] at hsq ⊢
  rw [mul_pow, hs, mul_one] at hsq
  linear_combination sg (cl b) (cl q.val) * hsq

/-- Equal germs are exactly equal rows on colours attained by infinitely many primes. -/
theorem signGerms_eq_iff {G : Type} [Finite G] (cl : PrimeIndex K → G) (u v : G → ℂ) :
    (Germ.ofFun (fun q => u (cl q)) : PrimeGerm K) = Germ.ofFun (fun q => v (cl q)) ↔
      ∀ i, (∃ᶠ q in cofinite, cl q = i) → u i = v i := by
  rw [Germ.coe_eq]
  constructor
  · intro he i hi
    obtain ⟨q,hq,heq⟩ := (hi.and_eventually he).exists
    simpa [hq] using heq
  · intro h
    have hall : ∀ᶠ q in cofinite, ∀ i, cl q = i → u i = v i := by
      apply eventually_all.mpr
      intro i
      by_cases hi : ∃ᶠ q in cofinite, cl q = i
      · exact Eventually.of_forall fun _ _ => h i hi
      · filter_upwards [not_frequently.mp hi] with q hq using fun he => (hq he).elim
    filter_upwards [hall] with q hq using hq _ rfl

/-- Colours attained by infinitely many primes outside the modulus. -/
def recurrentColours {G : Type} (c : I) (cl : I → G) : Set G :=
  {i | {q : PrimeIndex K | cl q.val = i ∧ IsCoprime q.val c}.Infinite}

/-- Discarding primes dividing a nonzero modulus preserves recurrence. -/
theorem mem_recurrentColours_iff {G : Type} {c : I} (hc : c ≠ 0) (cl : I → G) (i : G) :
    i ∈ recurrentColours c cl ↔ ∃ᶠ q : PrimeIndex K in cofinite, cl q.val = i := by
  change Set.Infinite _ ↔ _
  rw [← frequently_cofinite_iff_infinite]
  exact ⟨fun h => h.mono fun _ hq => hq.1, fun h => h.and_eventually (PrimeIndex.eventually_isCoprime hc)⟩

/-- Counting sign germs only requires the colour formula at almost every prime. -/
theorem signRowCount_eq_of_germs {c : I} {χ : I → Char} (hc : c ≠ 0)
    {G : Type} [Finite G] (cl : I → G) (sg : G → G → ℂ)
    (row : ∀ b, Good c b → signRow χ b = Germ.ofFun (fun q : PrimeIndex K => sg (cl b) (cl q.val))) :
    signRowCount c χ =
      ((fun b (i : recurrentColours c cl) => sg (cl b) i.val) '' {b | Good c b}).ncard := by
  simp only [signRowCount, Set.image_eq_range]
  refine Set.ncard_congr' ((Setoid.quotientKerEquivRange _).symm.trans
    ((Quotient.congrRight ?_).trans (Setoid.quotientKerEquivRange _)))
  intro a b
  change signRow χ a.val = signRow χ b.val ↔ _
  rw [row a a.property, row b b.property,
    signGerms_eq_iff (fun q => cl q.val)]
  exact ⟨fun h => funext fun i => h i.val ((mem_recurrentColours_iff hc cl i.val).mp i.property),
    fun h i hi => congrFun h ⟨i, (mem_recurrentColours_iff hc cl i).mpr hi⟩⟩

/-- Count the distinct rows of any witnessing reciprocity law on the recurrent colours. -/
theorem signRowCount_eq_recurrentRows {c : I} {χ : I → Char} {f : I → I} (hc : c ≠ 0)
    (hχ : IsQuadraticHeckeFamily c χ f) {G : Type} [Finite G] (cl : I → G) (sg : G → G → ℂ)
    (hs : ∀ i j, sg i j ^ 2 = 1)
    (hr : ∀ b q, Good c b → Good c q → IsCoprime b q → χ b q = χ q b * sg (cl b) (cl q)) :
    signRowCount c χ =
      ((fun b (i : recurrentColours c cl) => sg (cl b) i.val) '' {b | Good c b}).ncard :=
  signRowCount_eq_of_germs hc cl sg fun _ => signRow_eq hc hχ cl sg hs hr

theorem signRowCount_le_classImage {c : I} {χ : I → Char} {f : I → I} (hc : c ≠ 0)
    (hχ : IsQuadraticHeckeFamily c χ f) {G : Type} [Finite G] (cl : I → G) (sg : G → G → ℂ)
    (hs : ∀ i j, sg i j ^ 2 = 1)
    (hr : ∀ b q, Good c b → Good c q → IsCoprime b q → χ b q = χ q b * sg (cl b) (cl q)) :
    signRowCount c χ ≤ (cl '' {b | Good c b}).ncard := by
  rw [signRowCount_eq_recurrentRows hc hχ cl sg hs hr]
  simpa only [Set.image_image] using
    (Set.ncard_image_le (f := fun j (i : recurrentColours c cl) => sg j i.val)
      (s := cl '' {b | Good c b}))

theorem signRows_finite {c : I} {χ : I → Char} {f : I → I} (hc : c ≠ 0)
    (hχ : IsQuadraticHeckeFamily c χ f) : (signRow χ '' {b | Good c b}).Finite := by
  obtain ⟨G, _, _, cl, sg, _, _, hs, hr⟩ := hχ.2
  apply (Set.finite_range (fun i => (Germ.ofFun (fun q : PrimeIndex K => sg i (cl q.val)) : PrimeGerm K))).subset
  rintro _ ⟨b, hb, rfl⟩
  exact ⟨cl b, (signRow_eq hc hχ cl sg hs (fun b q hb hq hp => (hr b q hb.1 hb.2 hq.1 hq.2 hp).1) hb).symm⟩

/-- For every nonzero modulus `s`, equal ramification supports away from `s` give
equal quadratic inertia away from `2s`. The possible quotients factor through one
finite ray class group. Their values on fixed uniformisers give the sign functions
on good ideals. At a prime outside `s` where the quotient ramifies, both ideal
characters vanish. See Milne, *Class Field Theory*, I §§1.7–1.9, V Theorem 1.7
and Propositions 4.6–4.7. -/
def FiniteQuadraticTwists (s : I) : Prop :=
  ∃ T : Finset (I → ℤˣ), ∀ (x y : Char) (f g : I),
    IsPrimitiveRayCharacter f x → IsPrimitiveRayCharacter g y →
    values x ^ 2 = 1 → values y ^ 2 = 1 →
    (∀ p : PrimeIndex K, IsCoprime p.val s → (x p.val = 0 ↔ y p.val = 0)) →
    ∃ θ ∈ T, ∀ a, Good s a → x a = ((θ a : ℤ) : ℂ) * y a

omit [NumberField K] in
lemma primitive_one : IsPrimitiveRayCharacter (1 : I) (1 : Char) := by
  refine ⟨⟨one_ne_zero, ?_, ?_⟩, ?_⟩
  · intro a
    simp only [ne_eq, MonoidWithZeroHom.one_apply_eq_zero_iff, isCoprime_one_right, and_true]
  · intro x hx _
    apply MonoidWithZeroHom.one_apply_of_ne_zero
    simpa using hx
  · intro d hd _ _ _
    simpa only [Ideal.one_eq_top] using Ideal.isUnit_iff.mp (isUnit_iff_dvd_one.mpr hd)

lemma values_one : values (1 : Char) = (1 : PrimeGerm K) := by
  apply Germ.coe_eq.mpr
  exact Eventually.of_forall fun p => MonoidWithZeroHom.one_apply_of_ne_zero p.property.ne_zero

/-- If one factor is unramified, the primitive product agrees with the product of
ideal values, including the zeros of the other factor. -/
lemma eval_product (eval : UnramifiedTwistEvaluation K) {x y z : Char} {f g d : I}
    (hx : IsPrimitiveRayCharacter f x) (hy : IsPrimitiveRayCharacter g y)
    (hz : IsPrimitiveRayCharacter d z) (e : values x = values y * values z)
    {a : I} (ha : a ≠ 0) (hc : IsCoprime a d) : x a = y a * z a := by
  simpa [MonoidWithZeroHom.one_apply_of_ne_zero ha] using
    eval x y z 1 f g d 1 hx hy hz primitive_one (by simpa [values_one] using e) a (by simpa using hc)

theorem norm_le_of_germ_sq (eval : UnramifiedTwistEvaluation K) {δ : Char} {d : I}
    (hδ : IsPrimitiveRayCharacter d δ) (hsq : values δ ^ 2 = 1) (a : I) : ‖δ a‖ ≤ 1 := by
  by_cases hz : δ a = 0
  · simp [hz]
  obtain ⟨ha,hc⟩ := (hδ.1.2.1 a).mp hz
  have he := eval 1 1 δ δ 1 1 d d primitive_one primitive_one hδ hδ
    (by rw [values_one,one_mul,← sq,hsq]) a (hc.mul_right hc)
  rw [MonoidWithZeroHom.one_apply_of_ne_zero ha,one_mul,← sq] at he
  rcases sq_eq_one_iff.mp he.symm with e | e <;> simp [e]

/-- A product has a primitive representative. Minimise the conductor among ray
characters with the prescribed germ. -/
theorem exists_primitive_product {x y : Char} {f g : I} (hx : IsRayCharacter f x)
    (hy : IsRayCharacter g y) : ∃ d : I, ∃ δ : Char,
      IsPrimitiveRayCharacter d δ ∧ values δ = values x * values y := by
  let mods := {d : I | ∃ δ : Char, IsRayCharacter d δ ∧ values δ = values x * values y}
  have hfg : f*g ∈ mods := by
    refine ⟨x*y, ⟨mul_ne_zero hx.1 hy.1, ?_, ?_⟩, rfl⟩
    · intro a
      change x a * y a ≠ 0 ↔ _
      rw [mul_ne_zero_iff, hx.2.1, hy.2.1, IsCoprime.mul_right_iff]
      tauto
    · intro a ha he
      change x _ * y _ = 1
      rw [hx.2.2 a ha (Ideal.mul_le_left he), hy.2.2 a ha (Ideal.mul_le_right he), one_mul]
  obtain ⟨d, ⟨δ,hδ,he⟩, hmin⟩ := wellFounded_dvdNotUnit.has_min mods ⟨_,hfg⟩
  refine ⟨d,δ,⟨hδ,?_⟩,he⟩
  intro e hed ψ hψ hag
  by_contra hne
  apply hmin e (show e ∈ mods from ⟨ψ,hψ,?_⟩)
  · obtain ⟨t, ht⟩ := hed
    exact ⟨hψ.1,t,fun hu => hne (by simpa [Ideal.isUnit_iff.mp hu] using ht.symm),ht⟩
  · rw [← he]
    apply Germ.coe_eq.mpr
    filter_upwards [PrimeIndex.eventually_isCoprime hδ.1] with p hp using hag p.val p.property.ne_zero hp

/-- A recurrent prime column has exactly its own ramification support away from
the target modulus. Only products of two distinct primes of the same colour enter. -/
theorem recurrent_prime_support (eval : UnramifiedTwistEvaluation K) {c : I} (hc : c ≠ 0)
    {χ : I → Char} {f : I → I} (hχ : IsQuadraticHeckeFamily c χ f)
    {G : Type} (cl : I → G) (sg : G → G → ℂ)
    (law : ∀ a b, Good c a → Good c b → IsCoprime a b →
      χ a b = χ b a * sg (cl a) (cl b) ∧
      (cl a = cl b → ∃ ψ : Char, IsPrimitiveRayCharacter (a*b) ψ ∧
        ∀ d, d ≠ 0 → IsCoprime d (a*b) → IsCoprime d (f a) → IsCoprime d (f b) →
          ψ d = χ a d * star (χ b d)))
    (q : PrimeIndex K) (hq : Good c q.val)
    (hrec : ∃ᶠ l : PrimeIndex K in cofinite, cl l.val = cl q.val)
    (p : PrimeIndex K) (hp : Good c p.val) :
    χ q.val p.val = 0 ↔ ¬ IsCoprime p.val q.val := by
  have hav := (PrimeIndex.eventually_isCoprime hc).and
    ((PrimeIndex.eventually_isCoprime q.property.ne_zero).and
    ((PrimeIndex.eventually_isCoprime p.property.ne_zero).and
     (PrimeIndex.eventually_isCoprime (hχ.1 _ hp.1 hp.2).1.1.1)))
  obtain ⟨l, hcl, hlc, hlq, hlp, hlf⟩ := (hrec.and_eventually hav).exists
  have hl : Good c l.val := ⟨l.property.irreducible.squarefree,hlc⟩
  have hχp := ((hχ.1 _ hp.1 hp.2).1.1.2.1 l.val).mpr ⟨l.property.ne_zero,hlf⟩
  have hχl : χ l.val p.val ≠ 0 := fun h => hχp (by rw [(law _ _ hp hl hlp.symm).1,h,zero_mul])
  obtain ⟨ψ, hψ, he⟩ := (law _ _ hq hl hlq.symm).2 hcl.symm
  have ev := eval_product eval hψ (hχ.1 _ hq.1 hq.2).1 (hχ.1 _ hl.1 hl.2).1
    (values_primitive_product hχ hq hl he) p.property.ne_zero (((hχ.1 _ hl.1 hl.2).1.1.2.1 _).mp hχl).2
  have hn := hψ.1.2.1 p.val
  rw [ev,mul_ne_zero_iff, IsCoprime.mul_right_iff] at hn
  have := hlp.symm
  have := p.property.ne_zero
  tauto

end Masullo.QRH.MeanSquare.Comparison
