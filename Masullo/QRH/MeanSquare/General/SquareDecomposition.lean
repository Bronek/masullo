import Masullo.QRH.MeanSquare.General.DivisorSums

/-! # Splitting a nonzero ideal into its two squarefree factors and a square -/

noncomputable section

open Classical NumberField Ideal Finset UniqueFactorizationMonoid

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
local notation "NZ" => {v : 𝓘 // v ≠ 0}

private theorem square_factor_unique {a b v w : 𝓘} (ha : Squarefree a) (hb : Squarefree b)
    (hv : v ≠ 0) (hw : w ≠ 0) (he : a*v^2 = b*w^2) : v = w := by
  suffices normalizedFactors v = normalizedFactors w by
    rw [← prod_normalizedFactors_eq_self hv, ← prod_normalizedFactors_eq_self hw, this]
  apply Multiset.ext.mpr
  intro p
  have h := congrArg (fun j : 𝓘 => (normalizedFactors j).count p) he
  simp only [normalizedFactors_mul ha.ne_zero (pow_ne_zero 2 hv),
    normalizedFactors_mul hb.ne_zero (pow_ne_zero 2 hw), normalizedFactors_pow,
    Multiset.count_add, Multiset.count_nsmul] at h
  have h₁ := Multiset.nodup_iff_count_le_one.mp
    ((squarefree_iff_nodup_normalizedFactors ha.ne_zero).mp ha) p
  have h₂ := Multiset.nodup_iff_count_le_one.mp
    ((squarefree_iff_nodup_normalizedFactors hb.ne_zero).mp hb) p
  omega

/-- The bad squarefree factor, good squarefree factor and nonzero square root. -/
abbrev SquareFactors (s : 𝓘) :=
  {d : 𝓘 // d ∣ s} × {a : 𝓘 // Squarefree a ∧ IsCoprime a s} × NZ

private def joinFactors {s : 𝓘} (hs : Squarefree s) (t : SquareFactors s) : NZ :=
  ⟨t.1.val*t.2.1.val*t.2.2.val^2, mul_ne_zero (mul_ne_zero
    (hs.squarefree_of_dvd t.1.prop).ne_zero t.2.1.prop.1.ne_zero) (pow_ne_zero _ t.2.2.prop)⟩

private lemma joinFactors_bijective {s : 𝓘} (hs : Squarefree s) :
    Function.Bijective (joinFactors hs) := by
  constructor
  · rintro ⟨⟨d,hd⟩,⟨a,ha,hac⟩,⟨v,hv⟩⟩ ⟨⟨e,he⟩,⟨b,hb,hbc⟩,⟨w,hw⟩⟩ h
    replace h := congrArg Subtype.val h
    change d*a*v^2 = e*b*w^2 at h
    have hda := hac.symm.of_isCoprime_of_dvd_left hd
    have heb := hbc.symm.of_isCoprime_of_dvd_left he
    obtain rfl := square_factor_unique
      (squarefree_mul_iff.mpr ⟨hda.isRelPrime, hs.squarefree_of_dvd hd, ha⟩)
      (squarefree_mul_iff.mpr ⟨heb.isRelPrime, hs.squarefree_of_dvd he, hb⟩) hv hw h
    have heq := mul_right_cancel₀ (pow_ne_zero 2 hv) h
    have hde : d = e := dvd_antisymm
      ((hbc.symm.of_isCoprime_of_dvd_left hd).dvd_of_dvd_mul_right (heq ▸ dvd_mul_right d a))
      ((hac.symm.of_isCoprime_of_dvd_left he).dvd_of_dvd_mul_right (heq.symm ▸ dvd_mul_right e b))
    subst e
    obtain rfl := mul_left_cancel₀ (hs.squarefree_of_dvd hd).ne_zero heq
    rfl
  · rintro ⟨j,hj⟩
    obtain ⟨v,l,h,hl⟩ := exists_sq_mul_squarefree j
    have hv : v ≠ 0 := fun he => hj (by simpa [he] using h.symm)
    obtain ⟨a,b,ha,hb,hcop⟩ := _root_.extract_gcd l s
    have hsq := squarefree_mul_iff.mp (ha ▸ hl)
    have hab : IsCoprime a b := Ideal.isCoprime_iff_gcd.mpr (by simpa using hcop)
    have hac : IsCoprime a s := by
      have hd : IsCoprime (gcd l s) a := Ideal.isCoprime_iff_gcd.mpr
        (by simpa using gcd_isUnit_iff_isRelPrime.mpr hsq.1)
      exact hb ▸ hd.symm.mul_right hab
    refine ⟨(⟨gcd l s,gcd_dvd_right _ _⟩,⟨a,hsq.2.2,hac⟩,⟨v,hv⟩), Subtype.ext ?_⟩
    change gcd l s*a*v^2 = j
    rw [← ha, mul_comm, h]

/-- The unique decomposition used on both sides of [(9)](../../../../docs/gl-sieve/report.md#eq-9 "Report, §4"). -/
def squareFactorsEquiv {s : 𝓘} (hs : Squarefree s) : SquareFactors s ≃ NZ :=
  Equiv.ofBijective _ (joinFactors_bijective hs)

/-- The squarefree part outside the bad primes. -/
def goodSquarefreePart {s : 𝓘} (hs : Squarefree s) (j : NZ) : 𝓘 :=
  ((squareFactorsEquiv hs).symm j).2.1.val

@[simp] theorem goodSquarefreePart_join {s : 𝓘} (hs : Squarefree s) (t : SquareFactors s) :
    goodSquarefreePart hs (squareFactorsEquiv hs t) = t.2.1.val := by
  simp [goodSquarefreePart]

theorem goodSquarefreePart_dvd {s : 𝓘} (hs : Squarefree s) (j : NZ) :
    goodSquarefreePart hs j ∣ j.val := by
  obtain ⟨t,rfl⟩ := (squareFactorsEquiv hs).surjective j
  rw [goodSquarefreePart_join]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

/-- Sum over the head of the decomposition with an arbitrary finite set of
good squarefree factors. The other two coordinates run independently. -/
theorem tsum_squarefree_head {s : 𝓘} (hs : Squarefree s) (A : Finset 𝓘)
    (hA : ∀ a ∈ A, Squarefree a ∧ IsCoprime a s) (f : 𝓘 → ℂ)
    (hf : Summable fun j : NZ => f j.val) :
    (∑' j : NZ, if goodSquarefreePart hs j ∈ A then f j.val else 0) =
      ∑ d ∈ idealDivisors s, ∑ a ∈ A, ∑' v : NZ, f (d*a*v.val^2) := by
  let T := (↥(idealDivisors s) × ↥A × NZ)
  let ι (t : T) : NZ := squareFactorsEquiv hs
    (⟨t.1.val,(mem_idealDivisors hs.ne_zero).mp t.1.prop⟩,
      ⟨t.2.1.val,hA _ t.2.1.prop⟩,t.2.2)
  have hinj : Function.Injective ι := by
    intro t u h
    have e := (squareFactorsEquiv hs).injective h
    exact Prod.ext (Subtype.ext (congrArg (fun q => q.1.val) e))
      (Prod.ext (Subtype.ext (congrArg (fun q => q.2.1.val) e)) (congrArg (fun q => q.2.2) e))
  have hhead (t : T) : goodSquarefreePart hs (ι t) = t.2.1.val := goodSquarefreePart_join hs _
  rw [← hinj.tsum_eq (f := fun j : NZ => if goodSquarefreePart hs j ∈ A then f j.val else 0)]
  · rw [tsum_congr (g := fun t : T => f (ι t).val) (fun t => ite_eq_left ((hhead t).symm ▸ t.2.1.prop))]
    have hsum : Summable fun t : T => f (ι t).val := hf.comp_injective hinj
    rw [hsum.tsum_prod' fun d => hsum.prod_factor d, tsum_fintype,
      ← Finset.sum_coe_sort (idealDivisors s) (fun d => ∑ a ∈ A, ∑' v : NZ, f (d*a*v.val^2))]
    apply sum_congr rfl
    intro d _
    rw [(hsum.prod_factor d).tsum_prod' fun a => (hsum.prod_factor d).prod_factor a,
      tsum_fintype, ← Finset.sum_coe_sort A (fun a => ∑' v : NZ, f (d.val*a*v.val^2))]
    rfl
  · intro j hj
    obtain ⟨t,rfl⟩ := (squareFactorsEquiv hs).surjective j
    have ha : t.2.1.val ∈ A := by
      by_contra hn
      exact hj (by simp [hn])
    exact ⟨(⟨t.1.val,(mem_idealDivisors hs.ne_zero).mpr t.1.prop⟩,⟨t.2.1.val,ha⟩,t.2.2),rfl⟩

end Masullo.QRH.MeanSquare.General
