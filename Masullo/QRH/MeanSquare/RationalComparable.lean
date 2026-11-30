import Masullo.QRH.MeanSquare.RationalPrimeExchange
import Masullo.QRH.MeanSquare.RationalLowerSupport

/-! # Comparable conductors with a large fibre -/

open NumberField Ideal Finset Filter
open scoped Topology
namespace Masullo.QRH.MeanSquare.Rational

private def paired (S : Finset ℕ) (p q s : ℕ) : Prop :=
  ∃ r ∈ S, r ≠ p ∧ r ≠ q ∧ s = p*r

private noncomputable def replacement (S : Finset ℕ) (p q s : ℕ) : ℕ := open Classical in
  if paired S p q s then p*q else permuted (Equiv.swap p q) s

private lemma permuted_prime (σ : ℕ → ℕ) {r : ℕ} (hr : r.Prime) : permuted σ r = σ r := by
  simp [permuted, hr.primeFactors]

private lemma swap_bounds {p q n : ℕ} (hs : Squarefree n) (hpq : p ≤ 2*q) (hqp : q ≤ 2*p) :
    n ≤ 2*permuted (Equiv.swap p q) n ∧ permuted (Equiv.swap p q) n ≤ 2*n := by
  let S := n.primeFactors
  let R := (S.erase p).erase q
  have split (s : Finset ℕ) (k : ℕ) (f : ℕ → ℕ) : ∏ x ∈ s, f x =
      (if k ∈ s then f k else 1) * ∏ x ∈ s.erase k, f x := by
    by_cases h : k ∈ s
    · rw [ite_eq_left h, mul_prod_erase _ _ h]
    · simp [h]
  have factors (f : ℕ → ℕ) : ∏ x ∈ S, f x =
      (if p ∈ S then f p else 1) * (if q ∈ S.erase p then f q else 1) * ∏ x ∈ R, f x := by
    rw [split S p f, split (S.erase p) q f, mul_assoc]
  have rest : (∏ x ∈ R, Equiv.swap p q x) = ∏ x ∈ R, x := by
    apply prod_congr rfl
    intro x hx
    obtain ⟨hxq, hx⟩ := mem_erase.mp hx
    exact Equiv.swap_apply_of_ne_of_ne (mem_erase.mp hx).1 hxq
  have hn := (Nat.prod_primeFactors_of_squarefree hs).symm.trans (factors id)
  have he := factors (Equiv.swap p q)
  simp only [id_eq, Equiv.swap_apply_left, Equiv.swap_apply_right, rest] at hn he
  change n ≤ 2*(∏ x ∈ S, Equiv.swap p q x) ∧ (∏ x ∈ S, Equiv.swap p q x) ≤ 2*n
  rw [he]
  by_cases hp : p ∈ S <;> by_cases hq : q ∈ S.erase p <;> simp only [hp, hq, ↓reduceIte, one_mul,
    mul_one] at hn ⊢ <;> constructor <;> nlinarith [Nat.zero_le (∏ x ∈ R, x),
      Nat.mul_le_mul_right (∏ x ∈ R, x) hpq, Nat.mul_le_mul_right (∏ x ∈ R, x) hqp]

private theorem replacement_family (kr : PrimitiveKroneckerCharacters) {X : ℕ} (hX : 3 ≤ X)
    {p q : ℕ} (hp : p ∈ intervalPrimes X) (hq : q ∈ intervalPrimes X) (hne : p ≠ q) :
    let S := intervalPrimes X
    let P := ∏ r ∈ S, r
    let F := replacement S p q
    RealizesRadicands (modifiedRadicand P F) ∧
    (∀ n, Squarefree n → Odd n → n ≤ 2 * modifiedRadicand P F n ∧
      modifiedRadicand P F n ≤ 2*n) ∧
    ∀ r ∈ (S.erase p).erase q, modifiedRadicand P F (p*r) = p*q := by
  classical
  let S := intervalPrimes X
  let P := ∏ r ∈ S, r
  let σ := Equiv.swap p q
  have prime (r) (hr : r ∈ S) := (mem_intervalPrimes.mp hr).1
  have oddP : Odd P := Nat.coprime_two_right.mp (Nat.coprime_prod_left_iff.mpr
    fun r hr => Nat.coprime_two_right.mpr ((prime r hr).odd_iff.mpr
      (hX.trans (mem_intervalPrimes.mp hr).2.1.le)))
  have sqP : Squarefree P := product_squarefree prime
  have pf : P.primeFactors = S := Nat.primeFactors_prod prime
  have stable (r : ℕ) (hr : r ∈ S) : σ r ∈ S := by
    by_cases ep : r = p
    · simpa [σ, ep] using hq
    by_cases eq : r = q
    · simpa [σ, eq] using hp
    simpa [σ, Equiv.swap_apply_of_ne_of_ne ep eq] using hr
  have hprime (r : ℕ) (hr : r.Prime) : (σ r).Prime := by
    by_cases h : r ∈ S
    · exact prime _ (stable r h)
    · have h1 : r ≠ p := fun e => h (e ▸ hp)
      have h2 : r ≠ q := fun e => h (e ▸ hq)
      simpa [σ, Equiv.swap_apply_of_ne_of_ne h1 h2] using hr
  have ⟨hdvd, hsym⟩ := permuted_divisors sqP (show Function.Involutive σ from fun r => by simp [σ]) hprime
    (fun r hr => pf ▸ stable r (pf ▸ hr))
  have hpq := (Nat.coprime_primes (prime p hp) (prime q hq)).mpr hne
  have hpqP : p*q ∣ P := hpq.mul_dvd_of_dvd_of_dvd (dvd_prod_of_mem id hp) (dvd_prod_of_mem id hq)
  let F := replacement S p q
  have equivCop {s v : ℕ} (hc : s.Coprime v) : (F s).Coprime v ↔ (permuted σ s).Coprime v := by
    by_cases hh : paired S p q s
    · obtain ⟨r, hr, hrp, hrq, es⟩ := hh
      have hpr := (Nat.coprime_primes (prime p hp) (prime r hr)).mpr hrp.symm
      have hz : F s = p*q := ite_eq_left (show paired S p q s from ⟨r, hr, hrp, hrq, es⟩)
      rw [hz, es, permuted_mul σ hpr, permuted_prime σ (prime p hp), permuted_prime σ (prime r hr)]
      rw [es, Nat.coprime_mul_iff_left] at hc
      simp only [σ, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne hrp hrq, Nat.coprime_mul_iff_left]
      exact ⟨fun h => ⟨h.2, hc.2⟩, fun h => ⟨hc.1, h.1⟩⟩
    · rw [show F s = permuted σ s from ite_eq_right hh]
  have comp (r k : ℕ) (hr : r ∈ S) (hk : k ∈ S) : r ≤ 2*k := by
    have := (mem_intervalPrimes.mp hr).2.2
    have := (mem_intervalPrimes.mp hk).2.1
    omega
  refine ⟨finiteModificationFamily kr sqP oddP F ?_ ?_ ?_, ?_, ?_⟩
  · have h : ¬paired S p q 1 := by
      rintro ⟨r, hr, _, _, he⟩
      exact (prime p hp).ne_one ((Nat.eq_one_of_dvd_one ⟨r, he⟩))
    simp [F, replacement, h, permuted]
  · intro s hs
    by_cases h : paired S p q s
    · simpa only [F, replacement, ite_eq_left h] using hpqP
    · simpa only [F, replacement, ite_eq_right h] using hdvd s hs
  · intro s v hs hv hc
    exact (equivCop hc).trans ((hsym (ne_zero_of_dvd_ne_zero sqP.ne_zero hs)
      (ne_zero_of_dvd_ne_zero sqP.ne_zero hv)).trans (equivCop hc.symm).symm)
  · intro n hn _
    let s := smooth (4*P) n
    let t := rough (4*P) n
    have hst : s*t = n := split_parts _ hn.ne_zero
    have bound : s ≤ 2*F s ∧ F s ≤ 2*s := by
      by_cases h : paired S p q s
      · have e : F s = p*q := ite_eq_left h
        obtain ⟨r, hr, _, _, es⟩ := h
        rw [e, es]
        constructor <;> nlinarith [Nat.mul_le_mul_left p (comp r q hr hq), Nat.mul_le_mul_left p (comp q r hq hr)]
      · rw [show F s = permuted σ s from ite_eq_right h]
        exact swap_bounds (hn.squarefree_of_dvd (smooth_dvd_index _ n)) (comp p q hp hq) (comp q p hq hp)
    change n ≤ 2*(F s*t) ∧ F s*t ≤ 2*n
    constructor <;> nlinarith [Nat.mul_le_mul_right t bound.1, Nat.mul_le_mul_right t bound.2]
  · intro r hr
    obtain ⟨hrq, h⟩ := mem_erase.mp hr
    obtain ⟨hrp, hr⟩ := mem_erase.mp h
    have hpr := (Nat.coprime_primes (prime p hp) (prime r hr)).mpr hrp.symm
    have hd : p*r ∣ 4*P := (hpr.mul_dvd_of_dvd_of_dvd (dvd_prod_of_mem id hp) (dvd_prod_of_mem id hr)).trans
      (dvd_mul_left P 4)
    have hn := mul_ne_zero (prime p hp).ne_zero (prime r hr).ne_zero
    change F (smooth (4*P) (p*r)) * rough (4*P) (p*r) = p*q
    rw [smooth_eq_self_of_dvd hn hd, rough_eq_one_of_dvd hn hd, mul_one]
    exact ite_eq_left (show paired S p q (p*r) from ⟨r, hr, hrp, hrq, rfl⟩)

/-- Even a uniform two-sided comparison between conductor and index norms permits
a fibre of prime-pair columns large enough to violate uniformity. Here Y = 4X²
and the bound requires C (Y²)^ε ≥ X/(576 log X). -/
theorem comparableConductorCounterexample (kr : PrimitiveKroneckerCharacters) :
    ∀ᶠ X : ℕ in atTop, ∃ (χ : RatIdeal → RatIdeal →*₀ ℂ) (f : RatIdeal → RatIdeal),
      IsQuadraticHeckeFamily (ideal 4) χ f ∧
      (∀ b, Squarefree b → IsCoprime b (ideal 4) →
        absNorm b ≤ 2*absNorm (f b) ∧ absNorm (f b) ≤ 8*absNorm b) ∧
      let Y : ℕ := 4*X^2
      ∀ ε C : ℝ, SieveBound (sieveIdeals (ideal 4) Y) (sieveIdeals (ideal 4) Y)
        (fun a b => χ b a) (C*((Y : ℝ)*Y)^ε*(2*Y)) →
        (X : ℝ)/(576*Real.log X) ≤ C*((Y : ℝ)*Y)^ε := by
  classical
  have hlog := Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1/32)
  filter_upwards [eventually_intervalPrimes, eventually_ge_atTop 72,
    tendsto_natCast_atTop_atTop.eventually hlog] with X hcount hX hlog
  let S := intervalPrimes X
  let P := ∏ r ∈ S, r
  have hx : (0 : ℝ) < X := by exact_mod_cast (by omega : 0 < X)
  have hl : 0 < Real.log X := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hl' : Real.log X ≤ (1/32 : ℝ)*X := by
    simpa only [id_eq, Real.norm_eq_abs, abs_of_pos hl, abs_of_pos hx] using hlog
  have hc8 : (8 : ℝ) ≤ X/(4*Real.log X) := by rw [le_div_iff₀ (by positivity)]; linarith
  have hcard : 8 ≤ S.card := by exact_mod_cast hc8.trans hcount
  obtain ⟨p, hp, q, hq, hne⟩ := one_lt_card.mp (by omega : 1 < S.card)
  let T := (S.erase p).erase q
  let Y := 4*X^2
  let D := modifiedRadicand P (replacement S p q)
  obtain ⟨⟨χ, hf, he, _⟩, hbounds, hpair⟩ := replacement_family kr (by omega : 3 ≤ X) hp hq hne
  refine ⟨χ, _, hf, ?_, ?_⟩
  · intro b hb hc
    obtain ⟨h1, h2⟩ := hbounds _ (norm_squarefree.mp hb) (odd_norm hc)
    change absNorm b ≤ 2*absNorm (ideal (discriminant (D (absNorm b)))) ∧ _
    change absNorm b ≤ 2*D (absNorm b) at h1
    change D (absNorm b) ≤ 2*absNorm b at h2
    simp only [norm_ideal]
    change absNorm b ≤ 2*discriminant (D (absNorm b)) ∧ discriminant (D (absNorm b)) ≤ 8*absNorm b
    unfold discriminant
    split <;> constructor <;> omega
  dsimp only
  intro ε C h
  let R := (Ioc 0 Y).filter fun n => Odd n ∧ Squarefree n ∧ ¬p ∣ n ∧ ¬q ∣ n
  let V := T.image (fun r => ideal (p*r))
  have hpp := (mem_intervalPrimes.mp hp).1
  have hqq := (mem_intervalPrimes.mp hq).1
  have hxp := (mem_intervalPrimes.mp hp).2.1
  have hxq := (mem_intervalPrimes.mp hq).2.1
  have hrow := card_avoiding_two Y p q (by omega) (by omega)
  have hTc : T.card + 2 = S.card := by
    have h1 := card_erase_add_one hp
    have h2 := card_erase_add_one (mem_erase.mpr ⟨hne.symm, hq⟩)
    dsimp only [T]
    omega
  have hTc' : (T.card : ℝ) + 2 = S.card := by exact_mod_cast hTc
  have hT : (X : ℝ)/(8*Real.log X) ≤ T.card := by
    have hhalf : (X : ℝ)/(8*Real.log X) = (X/(4*Real.log X))/2 := by ring
    rw [hhalf]
    change (X : ℝ)/(4*Real.log X) ≤ S.card at hcount
    linarith
  have inj : Function.Injective (fun r => ideal (p*r)) := (Function.LeftInverse.injective norm_ideal).comp
    (mul_right_injective₀ hpp.ne_zero)
  have hVcard : V.card = T.card := card_image_of_injective _ inj
  have get {n : ℕ} (hn : Odd n) (hs : Squarefree n) (hy : n ≤ Y) : ideal n ∈ sieveIdeals (ideal 4) Y := by
    apply mem_filter.mpr
    refine ⟨(Set.Finite.mem_toFinset _).mpr ?_, norm_squarefree.mpr (by simpa using hs), norm_coprime.mpr ?_⟩
    · simpa only [Set.mem_ofPred_eq, Nat.floor_natCast, norm_ideal] using hy
    · simpa only [norm_ideal, show 4=2^2 by decide] using (Nat.coprime_two_right.mpr hn).pow_right 2
  have hR : R.image ideal ⊆ sieveIdeals (ideal 4) Y := by
    intro a ha
    obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
    obtain ⟨hn, ho, hs, _⟩ := mem_filter.mp hn
    exact get ho hs (mem_Ioc.mp hn).2
  have column {r : ℕ} (hr : r ∈ T) : ideal (p*r) ∈ sieveIdeals (ideal 4) Y := by
    obtain ⟨_, hr⟩ := mem_erase.mp hr
    obtain ⟨hrp, hr⟩ := mem_erase.mp hr
    obtain ⟨hr', hx, hle⟩ := mem_intervalPrimes.mp hr
    have hpr := (Nat.coprime_primes hpp hr').mpr hrp.symm
    apply get ((hpp.odd_iff.mpr (by omega)).mul (hr'.odd_iff.mpr (by omega)))
      ((Nat.squarefree_mul hpr).mpr ⟨hpp.prime.squarefree, hr'.prime.squarefree⟩)
    calc p*r ≤ (2*X)*(2*X) := Nat.mul_le_mul (mem_intervalPrimes.mp hp).2.2 hle
         _ = _ := by dsimp [Y]; ring
  have hV : V ⊆ sieveIdeals (ideal 4) Y := image_subset_iff.mpr fun _ hr => column hr
  have hnV := card_pos.mp (by rw [hVcard]; omega : 0 < V.card)
  let val (a : RatIdeal) : ℂ := (jacobiSym ((p*q : ℕ) : ℤ) (absNorm a) : ℤ)
  have test := repeatedColumn_bound (h.restrict hR hV) hnV val (by
    intro a ha b hb
    obtain ⟨r, hr, rfl⟩ := mem_image.mp hb
    have hg := (mem_rational_sieve (column hr)).2
    rw [he _ hg.1 hg.2 _ (odd_norm (mem_rational_sieve (hR ha)).2.2), norm_ideal, hpair r hr])
    (by
      intro a ha
      obtain ⟨n, hn, rfl⟩ := mem_image.mp ha
      obtain ⟨_, _, _, hpn, hqn⟩ := mem_filter.mp hn
      have hc := Nat.coprime_mul_iff_left.mpr ⟨hpp.coprime_iff_not_dvd.mpr hpn, hqq.coprime_iff_not_dvd.mpr hqn⟩
      rcases jacobiSym.eq_one_or_neg_one (a := ((p*q : ℕ) : ℤ)) (by simpa only [Int.gcd_natCast_natCast] using hc.gcd_eq_one)
        with e | e <;> simp only [val, norm_ideal, e, Int.cast_one, Int.cast_neg, norm_neg, norm_one])
  rw [hVcard, card_image_of_injective _ (Function.LeftInverse.injective norm_ideal)] at test
  have hlow := mul_le_mul hrow hT (by positivity) (by positivity)
  have hy : 0 < (Y : ℝ) := by dsimp [Y]; positivity
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_iff_left₀ hy).mp
  have ht : (Y : ℝ)/36*(X/(8*Real.log X)) ≤ C*((Y : ℝ)*Y)^ε*(2*Y) := hlow.trans test
  have e : (Y : ℝ)/36*(X/(8*Real.log X)) = (Y*X/288)/Real.log X := by ring
  rw [e, div_le_iff₀ hl] at ht
  nlinarith

end Masullo.QRH.MeanSquare.Rational
