import Masullo.QRH.MeanSquare.RationalRankOne
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Algebra.BigOperators.ModEq

/-! # Involutions of rational primes as Hecke-family indices -/

open NumberField Ideal Finset
open scoped NumberTheorySymbols
namespace Masullo.QRH.MeanSquare.Rational

/-- The product of the images of the prime divisors of a squarefree index. -/
def permuted (σ : ℕ → ℕ) (n : ℕ) := ∏ p ∈ n.primeFactors, σ p

lemma permuted_mul (σ : ℕ → ℕ) {a b : ℕ} (h : a.Coprime b) :
    permuted σ (a*b) = permuted σ a * permuted σ b := by
  simp only [permuted, h.primeFactors_mul, prod_union h.disjoint_primeFactors]

lemma product_squarefree {S : Finset ℕ} (h : ∀ p ∈ S, Nat.Prime p) :
    Squarefree (∏ p ∈ S, p) := by
  apply squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (h _ hp) (h _ hq)).mpr hpq)
  · exact fun p hp => (h p hp).prime.squarefree

private lemma factors_permuted {σ : ℕ → ℕ} (hi : Function.Injective σ)
    (hp : ∀ p, Nat.Prime p → Nat.Prime (σ p)) (n : ℕ) :
    (permuted σ n).primeFactors = n.primeFactors.image σ := by
  have he : permuted σ n = ∏ q ∈ n.primeFactors.image σ, q := (prod_image (f := id) (s := n.primeFactors) hi.injOn).symm
  rw [he, Nat.primeFactors_prod]
  intro q hq
  obtain ⟨p, h, rfl⟩ := mem_image.mp hq
  exact hp _ (Nat.prime_of_mem_primeFactors h)

lemma permuted_sf {σ : ℕ → ℕ} (hi : Function.Injective σ)
    (hp : ∀ p, Nat.Prime p → Nat.Prime (σ p)) (n : ℕ) : Squarefree (permuted σ n) := by
  rw [show permuted σ n = ∏ q ∈ n.primeFactors.image σ, q from (prod_image (f := id) (s := n.primeFactors) hi.injOn).symm]
  apply product_squarefree
  intro q hq
  obtain ⟨p, h, rfl⟩ := mem_image.mp hq
  exact hp _ (Nat.prime_of_mem_primeFactors h)

private lemma permuted_injective {σ : ℕ → ℕ} (hi : Function.Injective σ)
    (hp : ∀ p, Nat.Prime p → Nat.Prime (σ p)) {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (he : permuted σ a = permuted σ b) : a = b := by
  have h := congrArg Nat.primeFactors he
  simp only [factors_permuted hi hp, image_inj hi] at h
  rw [← Nat.prod_primeFactors_of_squarefree ha, h, Nat.prod_primeFactors_of_squarefree hb]

private lemma jacobi_injective {u v : ℕ} (hu : Squarefree u) (hv : Squarefree v)
    (huo : Odd u) (hvo : Odd v) (h : ∀ p : ℕ, Odd p → jacobiSym u p = jacobiSym v p) : u = v := by
  have side {i j : ℕ} (hi : Odd i) (hj : Squarefree j)
      (hij : ∀ p : ℕ, Odd p → jacobiSym i p = jacobiSym j p) : i.primeFactors ⊆ j.primeFactors := by
    intro p hp
    obtain ⟨pp, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have po := hi.of_dvd_nat hd
    have hz : jacobiSym i p = 0 := jacobiSym.eq_zero_iff.mpr ⟨pp.ne_zero, by
      simpa [Int.gcd_natCast_natCast, Nat.gcd_eq_right hd] using pp.ne_one⟩
    rw [hij p po] at hz
    have hh := (jacobiSym.eq_zero_iff.mp hz).2
    have hd' : p ∣ j := by
      by_contra hn
      exact hh (by simpa using (pp.coprime_iff_not_dvd.mpr hn).symm.gcd_eq_one)
    exact Nat.mem_primeFactors.mpr ⟨pp, hd', hj.ne_zero⟩
  have he := Subset.antisymm (side huo hv h) (side hvo hu (fun p hp => (h p hp).symm))
  rw [← Nat.prod_primeFactors_of_squarefree hu, he, Nat.prod_primeFactors_of_squarefree hv]

/-- A prime involution preserving the support of P permutes its divisors and has
symmetric coprimality tests on them. -/
theorem permuted_divisors {P : ℕ} (hP : Squarefree P) {σ : ℕ → ℕ} (hinv : Function.Involutive σ)
    (hp : ∀ p, Nat.Prime p → Nat.Prime (σ p))
    (hS : ∀ p ∈ P.primeFactors, σ p ∈ P.primeFactors) :
    (∀ s, s ∣ P → permuted σ s ∣ P) ∧
    (∀ {a b}, a ≠ 0 → b ≠ 0 → ((permuted σ a).Coprime b ↔ (permuted σ b).Coprime a)) := by
  let F := permuted σ
  have hdvd (s : ℕ) (hs' : s ∣ P) : F s ∣ P := by
    change permuted σ s ∣ P
    rw [← Nat.prod_primeFactors_of_squarefree (permuted_sf hinv.injective hp s),
      Nat.prod_primeFactors_dvd_iff hP.ne_zero, factors_permuted hinv.injective hp]
    intro q hq
    obtain ⟨p, h, rfl⟩ := mem_image.mp hq
    exact hS p (Nat.primeFactors_mono hs' hP.ne_zero h)
  have hsym {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) : (F a).Coprime b ↔ (F b).Coprime a := by
    have oneSide (u v : ℕ) (hv : v ≠ 0) (hu : u ≠ 0) (h : (F u).Coprime v) : (F v).Coprime u := by
      rw [← Nat.disjoint_primeFactors (permuted_sf hinv.injective hp v).ne_zero hu,
        factors_permuted hinv.injective hp, disjoint_left]
      intro q hq hqu
      obtain ⟨p, hpv, rfl⟩ := mem_image.mp hq
      have hh := h.disjoint_primeFactors
      change Disjoint (permuted σ u).primeFactors v.primeFactors at hh
      rw [factors_permuted hinv.injective hp, disjoint_left] at hh
      exact hh (mem_image.mpr ⟨σ p, hqu, hinv p⟩) hpv
    exact ⟨oneSide a b hb ha, oneSide b a ha hb⟩
  exact ⟨hdvd, hsym⟩

/-- A finite involution of odd primes preserves injectivity and coprime index multiplication.
Its effect on the odd-row matrix is to permute the prime factors of the numerator. -/
theorem primeExchangeFamily (kr : PrimitiveKroneckerCharacters) (S : Finset ℕ)
    (hs : ∀ p ∈ S, Nat.Prime p ∧ Odd p) (σ : ℕ → ℕ) (hinv : Function.Involutive σ)
    (hS : ∀ p ∈ S, σ p ∈ S) (hfix : ∀ p ∉ S, σ p = p) :
    ∃ (χ : RatIdeal → RatIdeal →*₀ ℂ) (f : RatIdeal → RatIdeal),
      IsQuadraticHeckeFamily (ideal 4) χ f ∧
      (∀ b, Squarefree b → IsCoprime b (ideal 4) → ∀ a, Odd (absNorm a) →
        χ b a = (jacobiSym (permuted σ (absNorm b)) (absNorm a) : ℤ)) ∧
      Set.InjOn χ {b | Squarefree b ∧ IsCoprime b (ideal 4)} ∧
      ∀ b d, Squarefree b → IsCoprime b (ideal 4) → Squarefree d → IsCoprime d (ideal 4) →
        IsCoprime b d → ∀ a, Odd (absNorm a) → χ (b*d) a = χ b a * χ d a := by
  classical
  let P := ∏ p ∈ S, p
  have hP : Squarefree P := product_squarefree fun p hp => (hs p hp).1
  have hpo : Odd P := Nat.coprime_two_right.mp (Nat.coprime_prod_left_iff.mpr
    (fun p hp => Nat.coprime_two_right.mpr (hs p hp).2))
  have hpf : P.primeFactors = S := Nat.primeFactors_prod fun p hp => (hs p hp).1
  have hp (p : ℕ) (h : Nat.Prime p) : Nat.Prime (σ p) := by
    by_cases h' : p ∈ S
    · exact (hs _ (hS _ h')).1
    · rwa [hfix _ h']
  let F := permuted σ
  have ⟨hdvd, hsym⟩ := permuted_divisors hP hinv hp (fun p h => hpf ▸ hS p (hpf ▸ h))
  obtain ⟨χ, hf, he, _⟩ := finiteModificationFamily kr hP hpo F (by simp [F, permuted])
    hdvd (fun s v h₁ h₂ _ => hsym (ne_zero_of_dvd_ne_zero hP.ne_zero h₁)
      (ne_zero_of_dvd_ne_zero hP.ne_zero h₂))
  have heq {n : ℕ} (hn : Squarefree n) : modifiedRadicand P F n = F n := by
    let s := smooth (4*P) n
    let t := rough (4*P) n
    have hst : s*t = n := split_parts _ hn.ne_zero
    have hsf : Squarefree t := hn.squarefree_of_dvd (rough_dvd _ n)
    have hc := (Nat.coprime_iff_isRelPrime.mpr (squarefree_mul_iff.mp (hst.symm ▸ hn)).1)
    have hft : F t = t := by
      rw [← Nat.prod_primeFactors_of_squarefree hsf]
      change permuted σ _ = _
      rw [Nat.prod_primeFactors_of_squarefree hsf]
      calc _ = ∏ p ∈ t.primeFactors, p := by
                 apply prod_congr rfl
                 intro p h
                 apply hfix
                 intro h'
                 have hpd : p ∣ P := dvd_prod_of_mem id h'
                 have hcp := (rough_coprime (4*P) hn.ne_zero).of_dvd_right (hpd.trans (dvd_mul_left ..))
                 exact (Nat.prime_of_mem_primeFactors h).ne_one
                   (hcp.symm.eq_one_of_dvd (Nat.dvd_of_mem_primeFactors h))
           _ = _ := Nat.prod_primeFactors_of_squarefree hsf
    change F s * t = F n
    rw [← hft]
    exact (permuted_mul σ hc).symm.trans (congrArg F hst)
  have hv (b) (hb : Squarefree b) (hc : IsCoprime b (ideal 4)) (a) (ho : Odd (absNorm a)) :
      χ b a = (jacobiSym (F (absNorm b)) (absNorm a) : ℤ) := by rw [he b hb hc a ho, heq (norm_squarefree.mp hb)]
  refine ⟨χ, _, hf, hv, ?_, ?_⟩
  · intro b hb d hd h
    have oddF (x : ℕ) (ho : Odd x) : Odd (F x) := by
      apply Nat.coprime_two_right.mp
      apply Nat.coprime_prod_left_iff.mpr
      intro p h
      apply Nat.coprime_two_right.mpr
      by_cases hm : p ∈ S
      · exact (hs _ (hS p hm)).2
      · rw [hfix _ hm]; exact ho.of_dvd_nat (Nat.dvd_of_mem_primeFactors h)
    apply (Function.LeftInverse.injective ideal_norm)
    apply permuted_injective hinv.injective hp (norm_squarefree.mp hb.1) (norm_squarefree.mp hd.1)
    apply jacobi_injective (permuted_sf hinv.injective hp _) (permuted_sf hinv.injective hp _)
      (oddF _ (odd_norm hb.2)) (oddF _ (odd_norm hd.2))
    intro p po
    have ho : Odd (absNorm (ideal p)) := by simpa using po
    have hh := (hv b hb.1 hb.2 (ideal p) ho).symm.trans
      ((congrArg (fun k : RatIdeal →*₀ ℂ => k (ideal p)) h).trans (hv d hd.1 hd.2 (ideal p) ho))
    simpa only [norm_ideal, Int.cast_inj] using hh
  · intro b d hb hc hd he hbd a ha
    rw [hv (b*d) (squarefree_mul_iff.mpr ⟨hbd.isRelPrime, hb, hd⟩) (hc.mul_left he) a ha,
      hv b hb hc a ha, hv d hd he a ha, map_mul]
    dsimp only [F]
    rw [permuted_mul σ (norm_coprime.mp hbd)]
    push_cast
    rw [jacobiSym.mul_left, Int.cast_mul]

/-- Pair every small odd prime with a distinct large prime congruent to one modulo X!. -/
private theorem exchange_at_cutoff (X : ℕ) :
    ∃ (S : Finset ℕ) (σ : ℕ → ℕ), (∀ p ∈ S, Nat.Prime p ∧ Odd p) ∧
      Function.Involutive σ ∧ (∀ p ∈ S, σ p ∈ S) ∧ (∀ p ∉ S, σ p = p) ∧
      ∀ p, Nat.Prime p → Odd p → p ≤ X → σ p ≡ 1 [MOD X.factorial] := by
  classical
  let A := (Icc 3 X).filter Nat.Prime
  let L := {p : ℕ | Nat.Prime p ∧ max 2 X < p ∧ p ≡ 1 [MOD X.factorial]}
  have hL : L.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro n
    obtain ⟨p, hp, hgt, hc⟩ := Nat.exists_prime_gt_modEq_one (max n (max 2 X)) (Nat.factorial_ne_zero X)
    exact ⟨p, ⟨hp, (le_max_right ..).trans_lt hgt, hc⟩, (le_max_left ..).trans_lt hgt⟩
  let : Infinite L := hL.to_subtype
  let f (p : ℕ) := (Infinite.natEmbedding L p).val
  have hf : Function.Injective f := Subtype.val_injective.comp (Infinite.natEmbedding L).injective
  have large (p) : f p ∈ L := (Infinite.natEmbedding L p).property
  have outside (p : ℕ) : f p ∉ A := by
    intro h
    exact ((le_max_right ..).trans_lt (large p).2.1).not_ge (mem_Icc.mp (mem_filter.mp h).1).2
  let σ p := if p ∈ A then f p else if p ∈ A.image f then Function.invFun f p else p
  have small {p : ℕ} (hp : p ∈ A) : σ p = f p := ite_eq_left hp
  have big {p : ℕ} (hp : p ∈ A) : σ (f p) = p := by
    simp only [σ, ite_eq_right (outside p), ite_eq_left (mem_image_of_mem f hp), Function.leftInverse_invFun hf p]
  let S := A ∪ A.image f
  have fixed (p : ℕ) (hp : p ∉ S) : σ p = p := by
    have hh := not_or.mp (fun h => hp (mem_union.mpr h))
    simp only [σ, ite_eq_right hh.1, ite_eq_right hh.2]
  refine ⟨S, σ, ?_, ?_, ?_, fixed, ?_⟩
  · intro p h
    rcases mem_union.mp h with h | h
    · obtain ⟨hi, hp⟩ := mem_filter.mp h
      exact ⟨hp, hp.odd_iff.mpr (mem_Icc.mp hi).1⟩
    · obtain ⟨q, _, rfl⟩ := mem_image.mp h
      exact ⟨(large q).1, (large q).1.odd_iff.mpr ((le_max_left ..).trans_lt (large q).2.1)⟩
  · intro p
    by_cases h : p ∈ S
    · rcases mem_union.mp h with h | h
      · rw [small h, big h]
      · obtain ⟨q, hq, rfl⟩ := mem_image.mp h
        rw [big hq, small hq]
    · rw [fixed p h, fixed p h]
  · intro p h
    rcases mem_union.mp h with h | h
    · rw [small h]; exact mem_union_right _ (mem_image_of_mem _ h)
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp h
      rw [big hq]; exact mem_union_left _ hq
  · intro p hp ho hX
    rw [small (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp.odd_iff.mp ho, hX⟩, hp⟩)]
    exact (large p).2.2

/-- Injectivity of the primitive characters and multiplicativity on coprime indices
still permit an all-ones block through every prescribed cutoff. -/
theorem injectiveRankOne (kr : PrimitiveKroneckerCharacters) (X : ℕ) (hX : 0 < X) :
    ∃ (χ : RatIdeal → RatIdeal →*₀ ℂ) (f : RatIdeal → RatIdeal),
      IsQuadraticHeckeFamily (ideal 4) χ f ∧ Set.InjOn χ {b | Squarefree b ∧ IsCoprime b (ideal 4)} ∧
      (∀ b d, Squarefree b → IsCoprime b (ideal 4) → Squarefree d → IsCoprime d (ideal 4) →
        IsCoprime b d → ∀ a, Odd (absNorm a) → χ (b*d) a = χ b a * χ d a) ∧
      (∀ a ∈ sieveIdeals (ideal 4) X, ∀ b ∈ sieveIdeals (ideal 4) X, χ b a = 1) ∧
      ∀ ε C : ℝ, SieveBound (sieveIdeals (ideal 4) X) (sieveIdeals (ideal 4) X)
        (fun a b => χ b a) (C*((X : ℝ)*X)^ε*(X+(X : ℝ))) → (X : ℝ)^(1-2*ε)/648 ≤ C := by
  obtain ⟨S, σ, hs, hi, hσ, hf, hc⟩ := exchange_at_cutoff X
  obtain ⟨χ, f, hχ, he, hinj, hmul⟩ := primeExchangeFamily kr S hs σ hi hσ hf
  have block (a) (ha : a ∈ sieveIdeals (ideal 4) X) (b) (hb : b ∈ sieveIdeals (ideal 4) X) :
      χ b a = 1 := by
    obtain ⟨hax, hsa, hca⟩ := mem_rational_sieve ha
    obtain ⟨hbx, hsb, hcb⟩ := mem_rational_sieve hb
    have hmod : permuted σ (absNorm b) ≡ 1 [MOD X.factorial] := by
      apply Nat.ModEq.prod_one
      intro p hp
      obtain ⟨hpp, hpd, hbn⟩ := Nat.mem_primeFactors.mp hp
      exact hc p hpp ((odd_norm hcb).of_dvd_nat hpd) ((Nat.le_of_dvd (Nat.pos_of_ne_zero hbn) hpd).trans hbx)
    have hmod' := hmod.of_dvd (Nat.dvd_factorial (Nat.pos_of_ne_zero (norm_squarefree.mp hsa).ne_zero) hax)
    have hj : jacobiSym (permuted σ (absNorm b)) (absNorm a) = jacobiSym 1 (absNorm a) := by
      apply jacobiSym.mod_left'
      exact_mod_cast (show permuted σ (absNorm b) % absNorm a = 1 % absNorm a from hmod')
    rw [he b hsb hcb a (odd_norm hca), hj]
    simp
  exact ⟨χ, f, hχ, hinj, hmul, block, fun _ _ => sieveConstant_of_ones hX block⟩

end Masullo.QRH.MeanSquare.Rational
