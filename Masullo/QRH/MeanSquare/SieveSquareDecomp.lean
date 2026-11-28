import Masullo.QRH.MeanSquare.SieveErrors

/-!
# The decomposition `j = a₁ a₂ v²`

A nonzero ideal of `𝓔` is uniquely `a₁ a₂ v²` with `a₁ ∣ sixRad`, `a₂` starred and `v ≠ ⊥`.
Here `a₂ = goodOddPart j`.
-/

noncomputable section

open NumberField Ideal Finset UniqueFactorizationMonoid
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "K" => CyclotomicField 3 ℚ
local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

private instance : IsCyclotomicExtension {3} ℚ K := CyclotomicField.isCyclotomicExtension 3 ℚ

section primes

lemma isCoprime_prime_iff {p x : Ideal 𝓔} (hp : Prime p) : IsCoprime p x ↔ ¬ p ∣ x := by
  constructor
  · intro h hd
    exact hp.not_isUnit (isCoprime_self.mp (h.of_isCoprime_of_dvd_right hd))
  · intro h
    have hm : p.IsMaximal := by
      have := Ideal.isPrime_of_prime hp
      exact Ideal.IsPrime.isMaximal inferInstance hp.ne_zero
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    exact h (Ideal.dvd_iff_le.mpr (by rw [hm.eq_of_le hne le_sup_left]; exact le_sup_right))

lemma sixRad_dvd_six : sixRad ∣ span {(6 : 𝓔)} := by
  have : span {(6 : 𝓔)} = span {(2 : 𝓔)} * span {(3 : 𝓔)} := by
    rw [Ideal.span_singleton_mul_span_singleton]; norm_num
  rw [this, sixRad]
  exact mul_dvd_mul dvd_rfl lambdaIdeal_dvd_three

lemma span_three_dvd_lambda_sq : span {(3 : 𝓔)} ∣ lambdaIdeal ^ 2 := by
  have h : eisOmega ^ 2 + eisOmega + 1 = 0 :=
    IsCyclotomicExtension.Rat.Three.eta_sq_add_eta_add_one
      (IsCyclotomicExtension.zeta_spec 3 ℚ K)
  rw [lambdaIdeal, Ideal.span_singleton_pow, span_singleton_dvd_span_singleton_iff_dvd]
  exact ⟨-eisOmega, by linear_combination h⟩

lemma six_dvd_sixRad_sq : span {(6 : 𝓔)} ∣ sixRad ^ 2 := by
  have : span {(6 : 𝓔)} = span {(2 : 𝓔)} * span {(3 : 𝓔)} := by
    rw [Ideal.span_singleton_mul_span_singleton]; norm_num
  rw [this, sixRad, mul_pow]
  exact mul_dvd_mul (dvd_pow_self _ two_ne_zero) span_three_dvd_lambda_sq

lemma awayFromSix_iff {a : Ideal 𝓔} : AwayFromSix a ↔ a ≠ ⊥ ∧ IsCoprime a sixRad := by
  constructor
  · intro h; exact ⟨h.1, isCoprime_sixRad h⟩
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    exact (h2.pow_right (n := 2)).of_isCoprime_of_dvd_right six_dvd_sixRad_sq

/-- For a prime ideal, meeting six is the same as dividing `sixRad`. -/
lemma isCoprime_six_iff {p : Ideal 𝓔} (hp : Prime p) :
    IsCoprime p (span {(6 : 𝓔)}) ↔ ¬ p ∣ sixRad := by
  rw [← isCoprime_prime_iff hp]
  constructor
  · intro h; exact h.of_isCoprime_of_dvd_right sixRad_dvd_six
  · intro h; exact (awayFromSix_iff.mpr ⟨hp.ne_zero, h⟩).2

end primes

section counts

/-- Multiplicity of `p` in `x`. -/
abbrev cnt (p x : Ideal 𝓔) : ℕ := (normalizedFactors x).count p

lemma prime_of_cnt_ne {p x : Ideal 𝓔} (h : cnt p x ≠ 0) : Prime p :=
  prime_of_normalized_factor p (Multiset.count_ne_zero.mp h)

lemma cnt_mul {p x y : Ideal 𝓔} (hx : x ≠ ⊥) (hy : y ≠ ⊥) :
    cnt p (x * y) = cnt p x + cnt p y := by
  rw [cnt, normalizedFactors_mul hx hy, Multiset.count_add]

lemma cnt_le_one {p x : Ideal 𝓔} (hx : Squarefree x) : cnt p x ≤ 1 :=
  Multiset.nodup_iff_count_le_one.mp
    ((squarefree_iff_nodup_normalizedFactors hx.ne_zero).mp hx) p

lemma dvd_of_cnt_ne {p x : Ideal 𝓔} (h : cnt p x ≠ 0) : p ∣ x :=
  dvd_of_mem_normalizedFactors (Multiset.count_ne_zero.mp h)

lemma eq_of_cnt_eq {x y : Ideal 𝓔} (hx : x ≠ ⊥) (hy : y ≠ ⊥) (h : ∀ p, cnt p x = cnt p y) :
    x = y := by
  have : normalizedFactors x = normalizedFactors y := Multiset.ext.mpr h
  rw [← prod_normalizedFactors_eq_self hx, ← prod_normalizedFactors_eq_self hy, this]

end counts

/-- The index set of the decomposition. -/
def SquareTriple (t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔) : Prop :=
  t.1 ∣ sixRad ∧ Starred t.2.1 ∧ t.2.2 ≠ ⊥

lemma SquareTriple.ne_bot_fst {t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔} (ht : SquareTriple t) :
    t.1 ≠ ⊥ := fun h => sixRad_ne_bot (by
    have := ht.1
    rw [h] at this
    exact zero_dvd_iff.mp this)

lemma SquareTriple.prod_ne_bot {t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔} (ht : SquareTriple t) :
    t.1 * t.2.1 * t.2.2 ^ 2 ≠ ⊥ :=
  mul_ne_zero (mul_ne_zero ht.ne_bot_fst ht.2.1.1.1) (pow_ne_zero _ ht.2.2)

open Classical in
/-- The multiplicities of a triple are determined by those of the product. -/
lemma SquareTriple.cnt_eq {t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔} (ht : SquareTriple t)
    (p : Ideal 𝓔) :
    cnt p t.1 = (if p ∣ sixRad then cnt p (t.1 * t.2.1 * t.2.2 ^ 2) % 2 else 0) ∧
    cnt p t.2.1 = (if p ∣ sixRad then 0 else cnt p (t.1 * t.2.1 * t.2.2 ^ 2) % 2) ∧
    cnt p t.2.2 = cnt p (t.1 * t.2.1 * t.2.2 ^ 2) / 2 := by
  obtain ⟨h1, h2, h3⟩ := ht
  have hsum : cnt p (t.1 * t.2.1 * t.2.2 ^ 2) = cnt p t.1 + cnt p t.2.1 + 2 * cnt p t.2.2 := by
    rw [sq, cnt_mul (mul_ne_zero (SquareTriple.ne_bot_fst ⟨h1, h2, h3⟩) h2.1.1)
      (mul_ne_zero h3 h3), cnt_mul (SquareTriple.ne_bot_fst ⟨h1, h2, h3⟩) h2.1.1,
      cnt_mul h3 h3]
    ring
  have c1 : cnt p t.1 ≤ 1 :=
    cnt_le_one ((sixRad_squarefree).squarefree_of_dvd h1)
  have c2 : cnt p t.2.1 ≤ 1 := cnt_le_one h2.2
  have d1 : cnt p t.1 ≠ 0 → p ∣ sixRad := fun h => (dvd_of_cnt_ne h).trans h1
  have d2 : cnt p t.2.1 ≠ 0 → ¬ p ∣ sixRad := fun h hd => by
    have hp := prime_of_cnt_ne h
    have := (isCoprime_six_iff hp).mp
      (h2.1.2.of_isCoprime_of_dvd_left (dvd_of_cnt_ne h))
    exact this hd
  by_cases hd : p ∣ sixRad
  · have : cnt p t.2.1 = 0 := by_contra fun h => d2 h hd
    simp only [hd, ↓reduceIte]
    omega
  · have : cnt p t.1 = 0 := by_contra fun h => hd (d1 h)
    simp only [hd, ↓reduceIte]
    omega

lemma squareTriple_unique {t t' : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔} (ht : SquareTriple t)
    (ht' : SquareTriple t') (h : t.1 * t.2.1 * t.2.2 ^ 2 = t'.1 * t'.2.1 * t'.2.2 ^ 2) :
    t = t' := by
  have hc : ∀ p, cnt p t.1 = cnt p t'.1 ∧ cnt p t.2.1 = cnt p t'.2.1 ∧
      cnt p t.2.2 = cnt p t'.2.2 := by
    intro p
    obtain ⟨a, b, c⟩ := ht.cnt_eq p
    obtain ⟨a', b', c'⟩ := ht'.cnt_eq p
    rw [h] at a b c
    exact ⟨a.trans a'.symm, b.trans b'.symm, c.trans c'.symm⟩
  ext1
  · exact eq_of_cnt_eq ht.ne_bot_fst ht'.ne_bot_fst fun p => (hc p).1
  · refine Prod.ext ?_ ?_
    · exact eq_of_cnt_eq ht.2.1.1.1 ht'.2.1.1.1 fun p => (hc p).2.1
    · exact eq_of_cnt_eq ht.2.2 ht'.2.2 fun p => (hc p).2.2

open Classical in
lemma exists_squareTriple_goodOddPart {j : Ideal 𝓔} (hj : j ≠ ⊥) :
    ∃ t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔, SquareTriple t ∧ t.2.1 = goodOddPart j ∧
      j = t.1 * t.2.1 * t.2.2 ^ 2 := by
  set S := (normalizedFactors j).toFinset with hS
  have hprime : ∀ p ∈ S, Prime p := fun p hp =>
    prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp)
  let Od : Finset (Ideal 𝓔) := S.filter fun p => Odd ((normalizedFactors j).count p)
  let A1 : Finset (Ideal 𝓔) := Od.filter fun p => p ∣ sixRad
  let A2 : Finset (Ideal 𝓔) := Od.filter fun p => ¬ p ∣ sixRad
  have hA2 : goodOddPart j = ∏ p ∈ A2, p := by
    unfold goodOddPart
    refine Finset.prod_congr ?_ fun _ _ => rfl
    ext p
    simp only [A2, Od, S, Finset.mem_filter, and_assoc]
    refine and_congr_right fun hp => and_congr_right fun _ => ?_
    exact isCoprime_six_iff (prime_of_normalized_factor p (Multiset.mem_toFinset.mp hp))
  refine ⟨(∏ p ∈ A1, p, ∏ p ∈ A2, p, ∏ p ∈ S, p ^ (cnt p j / 2)), ⟨?_, ⟨?_, ?_⟩, ?_⟩, hA2.symm, ?_⟩
  · refine Finset.prod_primes_dvd _ (fun p hp => hprime p ?_) fun p hp => ?_
    · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    · exact (Finset.mem_filter.mp hp).2
  · have hmem : ∀ p ∈ A2, p ∈ S := fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    refine awayFromSix_iff.mpr ⟨Finset.prod_ne_zero_iff.mpr fun p hp =>
      (hprime p (hmem p hp)).ne_zero, IsCoprime.prod_left fun p hp => ?_⟩
    exact (isCoprime_prime_iff (hprime p (hmem p hp))).mpr (Finset.mem_filter.mp hp).2
  · have hmem : ∀ p ∈ A2, p ∈ S := fun p hp =>
      (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_) fun p hp => ?_
    · have hpm := hprime p (hmem p hp)
      have hqm := hprime q (hmem q hq)
      have := Ideal.isPrime_of_prime hpm
      have := Ideal.isPrime_of_prime hqm
      exact (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne
        (Ideal.IsPrime.isMaximal inferInstance hpm.ne_zero)
        (Ideal.IsPrime.isMaximal inferInstance hqm.ne_zero) hpq)).isRelPrime
    · exact (hprime p (hmem p hp)).squarefree
  · refine Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hprime p hp).ne_zero
  · have hp2 : ∀ p ∈ S, p ^ cnt p j = (if Odd (cnt p j) then p else 1) *
        (p ^ (cnt p j / 2)) ^ 2 := fun p _ => by
      rw [← pow_mul, apply_ite (fun x => x * p ^ (cnt p j / 2 * 2)), one_mul]
      rcases Nat.mod_two_eq_zero_or_one (cnt p j) with h | h
      · have : ¬ Odd (cnt p j) := by rw [Nat.not_odd_iff_even]; exact Nat.even_iff.mpr h
        simp only [this, ↓reduceIte]
        congr 1; omega
      · have : Odd (cnt p j) := Nat.odd_iff.mpr h
        simp only [this, ↓reduceIte]
        rw [← pow_succ']; congr 1; omega
    have hOd : (∏ p ∈ A1, p) * ∏ p ∈ A2, p = ∏ p ∈ S, (if Odd (cnt p j) then p else 1) := by
      rw [Finset.prod_filter_mul_prod_filter_not, Finset.prod_filter]
    conv_lhs => rw [← prod_normalizedFactors_eq_self hj, Finset.prod_multiset_count]
    rw [hOd, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl hp2

theorem exists_unique_squareTriple {j : Ideal 𝓔} (hj : j ≠ ⊥) :
    ∃! t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔, SquareTriple t ∧ j = t.1 * t.2.1 * t.2.2 ^ 2 := by
  obtain ⟨t, ht, -, hjt⟩ := exists_squareTriple_goodOddPart hj
  exact ⟨t, ⟨ht, hjt⟩, fun t' ⟨ht', hjt'⟩ => squareTriple_unique ht' ht (hjt'.symm.trans hjt)⟩

/-- The map `t ↦ a₁ a₂ v²` from triples to nonzero ideals. -/
def squareTripleProd (t : {t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔 // SquareTriple t}) :
    {j : Ideal 𝓔 // j ≠ ⊥} :=
  ⟨t.1.1 * t.1.2.1 * t.1.2.2 ^ 2, t.2.prod_ne_bot⟩

lemma squareTripleProd_bijective : Function.Bijective squareTripleProd := by
  refine ⟨fun t t' h => Subtype.ext (squareTriple_unique t.2 t'.2 (congrArg Subtype.val h)),
    fun j => ?_⟩
  obtain ⟨t, ht, -, hjt⟩ := exists_squareTriple_goodOddPart j.2
  exact ⟨⟨t, ht⟩, Subtype.ext hjt.symm⟩

/-- `j ↦ (a₁, a₂, v)`. -/
def squareDecompEquiv :
    {j : Ideal 𝓔 // j ≠ ⊥} ≃ {t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔 // SquareTriple t} :=
  (Equiv.ofBijective squareTripleProd squareTripleProd_bijective).symm

@[simp] lemma squareDecompEquiv_symm_apply
    (t : {t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔 // SquareTriple t}) :
    ((squareDecompEquiv.symm t : {j : Ideal 𝓔 // j ≠ ⊥}) : Ideal 𝓔) =
      t.1.1 * t.1.2.1 * t.1.2.2 ^ 2 := by
  simp [squareDecompEquiv, squareTripleProd]

theorem goodOddPart_squareTriple {t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔} (ht : SquareTriple t) :
    goodOddPart (t.1 * t.2.1 * t.2.2 ^ 2) = t.2.1 := by
  obtain ⟨t0, ht0, h0, hj⟩ := exists_squareTriple_goodOddPart ht.prod_ne_bot
  rw [← h0, squareTriple_unique ht ht0 hj]

/-- On ideals prime to six the `s`-part is trivial and `v` is prime to six. -/
theorem squareTriple_of_away {t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔} (ht : SquareTriple t)
    (ha : AwayFromSix (t.1 * t.2.1 * t.2.2 ^ 2)) : t.1 = ⊤ ∧ AwayFromSix t.2.2 := by
  have hj := awayFromSix_iff.mp ha
  constructor
  · have h1 : IsCoprime t.1 sixRad :=
      hj.2.of_isCoprime_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right t.1 t.2.1) _)
    exact Ideal.isUnit_iff.mp (isCoprime_self.mp (h1.of_isCoprime_of_dvd_right ht.1))
  · exact awayFromSix_iff.mpr ⟨ht.2.2, hj.2.of_isCoprime_of_dvd_left
      ((dvd_pow_self t.2.2 two_ne_zero).mul_left _)⟩

open Classical in
/-- The pair character on a square: `Ψ(v)² = 1_{(v, bc) = 1}`. -/
theorem pairCharacter_sq_eq_ite (quad : DeloupTuraevTheorem1) {b c v : Ideal 𝓔}
    (h : IsReducedPair b c) (hv : v ≠ ⊥) :
    eisensteinQuadraticCharacter (b * c) v ^ 2 = if IsCoprime v (b * c) then 1 else 0 := by
  classical
  split_ifs with hcop
  · exact pairCharacter_sq quad h hv hcop
  · have : eisensteinQuadraticCharacter (b * c) v = 0 := by
      rw [Ideal.isCoprime_iff_sup_eq] at hcop
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hcop
      have hMv : v ≤ M := le_sup_left.trans hle
      have hMbc : b * c ≤ M := le_sup_right.trans hle
      have hMp : Prime M := Ideal.prime_of_isPrime (fun h0 => hv (le_bot_iff.mp (h0 ▸ hMv)))
        hM.isPrime
      obtain ⟨w, hw⟩ := Ideal.dvd_iff_le.mpr hMv
      have hp0 : eisensteinQuadraticCharacter (b * c) M = 0 := by
        have haway : AwayFromSix M := ⟨hMp.ne_zero,
          h.starred.1.2.of_isCoprime_of_dvd_left (Ideal.dvd_iff_le.mpr hMbc)⟩
        rw [eisensteinQuadraticCharacter_eq_zero_iff h.starred.1 haway]
        intro hc
        exact hMp.not_isUnit (isCoprime_self.mp (hc.of_isCoprime_of_dvd_right
          (Ideal.dvd_iff_le.mpr hMbc)))
      rw [hw, map_mul, hp0, zero_mul]
    rw [this]; norm_num

end Masullo.QRH.MeanSquare
