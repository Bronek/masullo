import Masullo.QRH.MeanSquare.General.IdealCount

/-! # Möbius inversion and Euler products on ideal divisors -/

noncomputable section

open NumberField Ideal Finset UniqueFactorizationMonoid

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓞ₖ" => 𝓞 k
local notation "𝓘" => Ideal 𝓞ₖ

open Classical in
def idealMoebius (a : 𝓘) : ℤ :=
  if Squarefree a then (-1) ^ (normalizedFactors a).card else 0

def mu (a : 𝓘) : ℂ := idealMoebius a

lemma norm_mu_le (a : 𝓘) : ‖mu a‖ ≤ 1 := by
  unfold mu idealMoebius
  split <;> simp

private lemma prime_of_mem_factors {g P : 𝓘} (hP : P ∈ (normalizedFactors g).toFinset) :
    Prime P :=
  prime_of_normalized_factor P (Multiset.mem_toFinset.mp hP)

private lemma normalizedFactors_prod_subset {g : 𝓘} {s : Finset (𝓘)}
    (hs : s ⊆ (normalizedFactors g).toFinset) : normalizedFactors (∏ P ∈ s, P) = s.val := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id']
  exact normalizedFactors_prod_of_prime fun P hP => prime_of_mem_factors (hs hP)

private lemma idealMoebius_prod_subset {g : 𝓘} {s : Finset (𝓘)}
    (hs : s ⊆ (normalizedFactors g).toFinset) : idealMoebius (∏ P ∈ s, P) = (-1) ^ s.card := by
  have h0 : ∏ P ∈ s, P ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun P hP => (prime_of_mem_factors (hs hP)).ne_zero
  have hsq : Squarefree (∏ P ∈ s, P) := by
    rw [squarefree_iff_nodup_normalizedFactors h0, normalizedFactors_prod_subset hs]
    exact s.nodup
  simp only [idealMoebius, hsq, ↓reduceIte, normalizedFactors_prod_subset hs, Finset.card_val]

private lemma prod_factors_eq {g : 𝓘} (hg : Squarefree g) :
    ∏ P ∈ (normalizedFactors g).toFinset, P = g := by
  rw [Finset.prod_eq_multiset_prod, Multiset.map_id', Multiset.toFinset_val,
    ((squarefree_iff_nodup_normalizedFactors hg.ne_zero).1 hg).dedup]
  exact associated_iff_eq.1 (prod_normalizedFactors hg.ne_zero)

/-- The divisors of a squarefree ideal are the products of sets of its prime factors. -/
private lemma dvd_iff_mem_image {g e : 𝓘} (hg : Squarefree g) :
    e ∣ g ↔ e ∈ (normalizedFactors g).toFinset.powerset.image (fun s => ∏ P ∈ s, P) := by
  rw [Finset.mem_image]
  constructor
  · intro h
    have he0 : e ≠ 0 := fun h0 => hg.ne_zero (zero_dvd_iff.mp (h0 ▸ h))
    refine ⟨(normalizedFactors e).toFinset, Finset.mem_powerset.mpr fun P hP => ?_,
      prod_factors_eq (Squarefree.squarefree_of_dvd h hg)⟩
    rw [Multiset.mem_toFinset] at hP ⊢
    exact Multiset.subset_of_le
      ((dvd_iff_normalizedFactors_le_normalizedFactors he0 hg.ne_zero).mp h) hP
  · rintro ⟨s, hs, rfl⟩
    exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.mem_powerset.mp hs)).trans
      (prod_factors_eq hg).dvd

/-- A finite sum over the divisors of a squarefree ideal, indexed by sets of prime factors. -/
lemma finsum_dvd_eq_sum {g : 𝓘} (hg : Squarefree g) (f : 𝓘 → ℂ) :
    ∑ᶠ e : {e : 𝓘 // e ∣ g}, f e =
      ∑ s ∈ (normalizedFactors g).toFinset.powerset, f (∏ P ∈ s, P) := by
  classical
  have hset : {e : 𝓘 | e ∣ g} =
      ↑((normalizedFactors g).toFinset.powerset.image (fun s => ∏ P ∈ s, P)) :=
    Set.ext fun e => dvd_iff_mem_image hg
  calc ∑ᶠ e : {e : 𝓘 // e ∣ g}, f e = ∑ᶠ e ∈ {e : 𝓘 | e ∣ g}, f e :=
        finsum_set_coe_eq_finsum_mem (f := f) {e : 𝓘 | e ∣ g}
    _ = _ := by rw [hset, finsum_mem_coe_finset]
    _ = _ := by
      refine Finset.sum_image fun s hs t ht hst => Finset.val_injective ?_
      have h := congrArg normalizedFactors hst
      rwa [normalizedFactors_prod_subset (Finset.mem_powerset.mp hs),
        normalizedFactors_prod_subset (Finset.mem_powerset.mp ht)] at h

open Classical in
/-- Möbius inversion of the coprimality indicator over the divisors of a squarefree ideal. -/
lemma sum_moebius_dvd_ideal {g : 𝓘} (hg : g ≠ ⊥) (c : 𝓘) :
    ∑ s ∈ (normalizedFactors g).toFinset.powerset,
      (if ∏ P ∈ s, P ∣ c then (idealMoebius (∏ P ∈ s, P) : ℂ) else 0) =
      if IsCoprime c g then 1 else 0 := by
  set F := (normalizedFactors g).toFinset
  set Fc := F.filter (· ∣ c)
  have h1 : ∀ s ∈ F.powerset,
      (if ∏ P ∈ s, P ∣ c then (idealMoebius (∏ P ∈ s, P) : ℂ) else 0) =
        if s ⊆ Fc then (((-1 : ℤ) ^ s.card : ℤ) : ℂ) else 0 := by
    intro s hs
    have hs' := Finset.mem_powerset.mp hs
    have hiff : ∏ P ∈ s, P ∣ c ↔ s ⊆ Fc := by
      constructor
      · intro h P hP
        exact Finset.mem_filter.mpr ⟨hs' hP, (Finset.dvd_prod_of_mem _ hP).trans h⟩
      · intro h
        exact Finset.prod_primes_dvd _ (fun P hP => prime_of_mem_factors (hs' hP))
          fun P hP => (Finset.mem_filter.mp (h hP)).2
    rw [if_congr hiff rfl rfl, idealMoebius_prod_subset hs']
  rw [Finset.sum_congr rfl h1, ← Finset.sum_filter]
  have hfil : F.powerset.filter (· ⊆ Fc) = Fc.powerset := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans (Finset.filter_subset _ _), h⟩⟩
  rw [hfil, ← Int.cast_sum, Finset.sum_powerset_neg_one_pow_card]
  have hiff : Fc = ∅ ↔ IsCoprime c g := by
    rw [Finset.eq_empty_iff_forall_notMem]
    constructor
    · intro h
      by_contra hc
      obtain ⟨M, hm, hle⟩ := exists_le_maximal _ (mt isCoprime_iff_sup_eq.mpr hc)
      have hgM : g ≤ M := le_sup_right.trans hle
      have hM0 : M ≠ ⊥ := fun h0 => hg (eq_bot_iff.mpr (h0 ▸ hgM))
      have hP : Prime M := (Ideal.prime_iff_isPrime hM0).mpr hm.isPrime
      exact h M (Finset.mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr
        ((UniqueFactorizationMonoid.mem_normalizedFactors_iff hg).mpr ⟨hP, dvd_iff_le.mpr hgM⟩),
        dvd_iff_le.mpr (le_sup_left.trans hle)⟩)
    · intro hc P hP
      obtain ⟨hPF, hPc⟩ := Finset.mem_filter.mp hP
      exact (prime_of_mem_factors hPF).not_isUnit
        (hc.isUnit_of_dvd' hPc (dvd_of_mem_normalizedFactors (Multiset.mem_toFinset.mp hPF)))
  by_cases h : IsCoprime c g <;> simp [hiff, h]

lemma finsum_dvd_eq_sum_idealDivisors {g : 𝓘} (hg : g ≠ ⊥) (f : 𝓘 → ℂ) :
    ∑ᶠ e : {e : 𝓘 // e ∣ g}, f e = ∑ e ∈ idealDivisors g, f e := by
  have hs : {e : 𝓘 | e ∣ g} = ↑(idealDivisors g) := by
    ext e
    simp [mem_idealDivisors hg]
  rw [← finsum_mem_coe_finset, ← hs]
  exact finsum_set_coe_eq_finsum_mem {e : 𝓘 | e ∣ g}

lemma sum_idealDivisors_moebius {z : 𝓘} (hz : z ≠ ⊥) (hsq : Squarefree z)
    (c : 𝓘) : open Classical in
    ∑ v ∈ idealDivisors z, (if v ∣ c then (idealMoebius v : ℂ) else 0) =
      if IsCoprime c z then 1 else 0 := by
  classical
  rw [← finsum_dvd_eq_sum_idealDivisors hz,
    finsum_dvd_eq_sum hsq (fun e => if e ∣ c then (idealMoebius e : ℂ) else 0)]
  convert sum_moebius_dvd_ideal hz c

private lemma sum_idealDivisors_eq_sum_powerset {j : 𝓘} (hj : Squarefree j)
    (f : 𝓘 → ℂ) :
    ∑ d ∈ idealDivisors j, f d =
      ∑ s ∈ (normalizedFactors j).toFinset.powerset, f (∏ P ∈ s, P) := by
  rw [← finsum_dvd_eq_sum_idealDivisors hj.ne_zero, finsum_dvd_eq_sum hj]

/-- `Σ_{d ∣ j} φ(d) = ∏_{p ∣ j} (1 + φ(p))` for squarefree `j`. -/
theorem sum_idealDivisors_eq_prod {j : 𝓘} (hj : Squarefree j) (φ : 𝓘 →* ℂ) :
    ∑ d ∈ idealDivisors j, φ d = ∏ p ∈ (normalizedFactors j).toFinset, (1 + φ p) := by
  rw [sum_idealDivisors_eq_sum_powerset hj, Finset.prod_one_add]
  exact Finset.sum_congr rfl fun s _ => map_prod φ _ _

/-- `Σ_{d ∣ j} μ(d) φ(d) = ∏_{p ∣ j} (1 - φ(p))` for squarefree `j`. -/
theorem sum_idealDivisors_mu_eq_prod {j : 𝓘} (hj : Squarefree j) (φ : 𝓘 →* ℂ) :
    ∑ d ∈ idealDivisors j, mu d * φ d = ∏ p ∈ (normalizedFactors j).toFinset, (1 - φ p) := by
  simp only [sub_eq_add_neg]
  rw [sum_idealDivisors_eq_sum_powerset hj (fun d => mu d * φ d), Finset.prod_one_add]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hs := Finset.mem_powerset.mp hs
  rw [show mu (∏ P ∈ s, P) = (-1)^s.card by simpa [mu] using congrArg (Int.cast : ℤ → ℂ) (idealMoebius_prod_subset hs), map_prod, Finset.prod_neg]

/-- The prime factors of a coprime product are the disjoint union of those of the factors. -/
theorem prod_normalizedFactors_mul {x y : 𝓘} (hx : x ≠ ⊥) (hy : y ≠ ⊥) (h : IsCoprime x y)
    (f : 𝓘 → ℂ) :
    ∏ p ∈ (normalizedFactors (x * y)).toFinset, f p =
      (∏ p ∈ (normalizedFactors x).toFinset, f p) * ∏ p ∈ (normalizedFactors y).toFinset, f p := by
  classical
  rw [normalizedFactors_mul hx hy, Multiset.toFinset_add, Finset.prod_union]
  rw [Finset.disjoint_left]
  intro p hpx hpy
  rw [Multiset.mem_toFinset] at hpx hpy
  have hp : Prime p := prime_of_normalized_factor p hpx
  exact hp.not_isUnit (h.isUnit_of_dvd' (dvd_of_mem_normalizedFactors hpx)
    (dvd_of_mem_normalizedFactors hpy))

/-! ### Coprime pairs -/

open Classical in
/-- Möbius detection of `(b, c) = 1` over any finite set containing the divisors of `c`. -/
theorem sum_mu_dvd_dvd {b c : 𝓘} (hc : Squarefree c) {T : Finset (𝓘)}
    (hT : ∀ r, r ∣ c → r ∈ T) :
    ∑ r ∈ T, (if r ∣ b ∧ r ∣ c then mu r else 0) = if IsCoprime b c then 1 else 0 := by
  have hc0 : c ≠ ⊥ := hc.ne_zero
  have hsub : idealDivisors c ⊆ T := fun r hr => hT r ((mem_idealDivisors hc0).mp hr)
  rw [← Finset.sum_subset hsub, ← sum_idealDivisors_moebius hc0 hc b]
  · refine Finset.sum_congr rfl fun r hr => ?_
    have := (mem_idealDivisors hc0).mp hr
    simp [this, mu]
  · intro r _ hr
    have : ¬ r ∣ c := fun h => hr ((mem_idealDivisors hc0).mpr h)
    simp [this]

/-- For coprime `b, c`, the divisors of `b c` are the products `d₁ d₂`, `d₁ ∣ b`, `d₂ ∣ c`. -/
theorem sum_idealDivisors_mul_coprime {b c : 𝓘} (hb : b ≠ ⊥) (hc : c ≠ ⊥)
    (h : IsCoprime b c) {M : Type*} [AddCommMonoid M] (F : 𝓘 → M) :
    ∑ d ∈ idealDivisors (b * c), F d =
      ∑ d₁ ∈ idealDivisors b, ∑ d₂ ∈ idealDivisors c, F (d₁ * d₂) := by
  have hbc : b * c ≠ ⊥ := mul_ne_zero hb hc
  have htop : b ⊔ c = ⊤ := Ideal.isCoprime_iff_sup_eq.mp h
  -- `d₁ = d₁ d₂ ⊔ b` for `b ≤ d₁` and `c ≤ d₂`
  have key : ∀ {d₁ d₂ x y : 𝓘}, x ⊔ y = ⊤ → x ≤ d₁ → y ≤ d₂ → d₁ = d₁ * d₂ ⊔ x :=
    fun {d₁ d₂ x y} hxy hx hy => by
      refine le_antisymm ?_ (sup_le (Ideal.mul_le_inf.trans inf_le_left) hx)
      have h2 : d₂ ⊔ x = ⊤ := eq_top_iff.mpr
        (hxy.symm.le.trans (sup_le le_sup_right (hy.trans le_sup_left)))
      calc d₁ = d₁ * (d₂ ⊔ x) := by rw [h2, Ideal.mul_top]
        _ = d₁ * d₂ ⊔ d₁ * x := Ideal.mul_sup _ _ _
        _ ≤ d₁ * d₂ ⊔ x := sup_le_sup_left (Ideal.mul_le_inf.trans inf_le_right) _
  have mle : ∀ I J : 𝓘, I * J ≤ I := fun _ _ => Ideal.mul_le_inf.trans inf_le_left
  have mre : ∀ I J : 𝓘, I * J ≤ J := fun _ _ => Ideal.mul_le_inf.trans inf_le_right
  rw [← Finset.sum_product']
  refine (Finset.sum_nbij' (fun p => p.1 * p.2) (fun d => (d ⊔ b, d ⊔ c)) ?_ ?_ ?_ ?_ ?_).symm
  · intro p hp
    simp only [Finset.mem_product, mem_idealDivisors hb,
      mem_idealDivisors hc] at hp
    rw [mem_idealDivisors hbc]
    exact mul_dvd_mul hp.1 hp.2
  · intro d hd
    simp only [Finset.mem_product, mem_idealDivisors hb, mem_idealDivisors hc,
      Ideal.dvd_iff_le]
    exact ⟨le_sup_right, le_sup_right⟩
  · intro p hp
    simp only [Finset.mem_product, mem_idealDivisors hb,
      mem_idealDivisors hc, Ideal.dvd_iff_le] at hp
    have e1 := key htop hp.1 hp.2
    have e2 := key (sup_comm b c ▸ htop) hp.2 hp.1
    rw [mul_comm] at e2
    exact Prod.ext e1.symm e2.symm
  · intro d hd
    rw [mem_idealDivisors hbc, Ideal.dvd_iff_le] at hd
    simp only
    refine le_antisymm ?_ ?_
    · rw [Ideal.sup_mul, Ideal.mul_sup, Ideal.mul_sup]
      exact sup_le (sup_le (mle _ _) (mle _ _)) (sup_le (mre _ _) hd)
    · have e : d = b * d ⊔ d * c := by
        rw [mul_comm b d, ← Ideal.mul_sup, htop, Ideal.mul_top]
      have h1 : b * d ≤ (d ⊔ b) * (d ⊔ c) := Ideal.mul_mono le_sup_right le_sup_left
      have h2 : d * c ≤ (d ⊔ b) * (d ⊔ c) := Ideal.mul_mono le_sup_left le_sup_right
      calc d = b * d ⊔ d * c := e
        _ ≤ (d ⊔ b) * (d ⊔ c) := sup_le h1 h2
  · intro _ _; rfl


lemma idealMoebius_mul {𝔟 𝔠 : 𝓘} (h : IsCoprime 𝔟 𝔠) :
    idealMoebius (𝔟 * 𝔠) = idealMoebius 𝔟 * idealMoebius 𝔠 := by
  unfold idealMoebius
  by_cases hb : Squarefree 𝔟
  · by_cases hc : Squarefree 𝔠
    · simp only [squarefree_mul_iff.2 ⟨h.isRelPrime, hb, hc⟩, hb, hc, ↓reduceIte,
        normalizedFactors_mul hb.ne_zero hc.ne_zero, Multiset.card_add, pow_add]
    · have h' : ¬ Squarefree (𝔟 * 𝔠) := fun h' => hc (squarefree_mul_iff.1 h').2.2
      simp [hc, h']
  · have h' : ¬ Squarefree (𝔟 * 𝔠) := fun h' => hb (squarefree_mul_iff.1 h').2.1
    simp [hb, h']

/-- Split the Möbius weight of the direct side between `d₀ ∣ sg` and `d' ∣ bc`. -/
theorem sum_mu_coprime_split {u v : 𝓘} (hu : u ≠ 0) (hv : v ≠ 0) (hc : IsCoprime u v)
    (F : 𝓘 → ℂ) :
    ∑ d ∈ idealDivisors (u*v), mu d * F d =
    ∑ e ∈ idealDivisors u, mu e * ∑ d ∈ idealDivisors v, mu d * F (e*d) := by
  rw [sum_idealDivisors_mul_coprime hu hv hc]
  refine sum_congr rfl fun e he => ?_
  rw [mul_sum]
  refine sum_congr rfl fun d hd => ?_
  have h := (hc.of_isCoprime_of_dvd_left ((mem_idealDivisors hu).mp he)).of_isCoprime_of_dvd_right
    ((mem_idealDivisors hv).mp hd)
  simp only [mu, idealMoebius_mul h, Int.cast_mul, mul_assoc]

theorem card_idealDivisors_of_squarefree {a : 𝓘} (ha : Squarefree a) :
    (idealDivisors a).card = 2^(normalizedFactors a).toFinset.card := by
  have h := sum_idealDivisors_eq_sum_powerset ha (fun _ => (1:ℂ))
  have h' : ((idealDivisors a).card : ℂ) = (2:ℂ)^(normalizedFactors a).toFinset.card := by simpa using h
  exact_mod_cast h'

end Masullo.QRH.MeanSquare.General
