import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings

/-! # Totally positive prime parameters outside a finite set -/

noncomputable section

open Classical Ideal NumberField IsDedekindDomain Finset
open scoped nonZeroDivisors

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
local notation "𝓟" => HeightOneSpectrum (𝓞 k)

/-- Off the exceptional set, the principal divisor of the totally positive
parameter of a prime is exactly that prime. The witness is integral. -/
def PrimeParameters (S : Finset 𝓟) (x : 𝓘 → kˣ) : Prop :=
  ∀ p : 𝓟, p ∉ S → ∃ (a : 𝓞 k) (h : 𝓘), (a : k) = x p.asIdeal ∧
    (∀ σ : k →+* ℝ, 0 < σ a) ∧ span {a} = p.asIdeal * h ∧
    ∀ v : 𝓟, v.asIdeal ∣ h → v ∈ S

/-- Choose integral representatives of the ordinary ideal classes and of the
sign patterns attained at the real embeddings. Adjoining their prime divisors
to those of (2)c supplies a single exceptional set for all prime parameters. -/
theorem exists_primeParameters {c : 𝓘} (hc : c ≠ 0) :
    ∃ (S : Finset 𝓟) (x : 𝓘 → kˣ),
      (∀ v : 𝓟, v.asIdeal ∣ span {(2 : 𝓞 k)} * c → v ∈ S) ∧ PrimeParameters S x := by
  classical
  let A : ClassGroup (𝓞 k) → 𝓘⁰ := fun C => (ClassGroup.mk0_surjective C).choose
  have hA (C : ClassGroup (𝓞 k)) : ClassGroup.mk0 (A C) = C :=
    (ClassGroup.mk0_surjective C).choose_spec
  let sign (a : (𝓞 k)⁰) (σ : k →+* ℝ) : Bool := decide (0 < σ (a.val : k))
  let Z := Set.range sign
  let z (t : Z) : (𝓞 k)⁰ := t.property.choose
  have hz (t : Z) : sign (z t) = t.val := t.property.choose_spec
  let : Fintype Z := Fintype.ofFinite _
  let I := span {(2 : 𝓞 k)} * c
  have hI : I ≠ 0 := mul_ne_zero (span_singleton_eq_bot.not.mpr (by norm_num)) hc
  let S₀ := (Ideal.finite_factors hI).toFinset
  let S₁ := univ.biUnion fun C => (Ideal.finite_factors (nonZeroDivisors.coe_ne_zero (A C))).toFinset
  have zne (t : Z) : span {(z t).val} ≠ (0 : 𝓘) :=
    span_singleton_eq_bot.not.mpr (nonZeroDivisors.coe_ne_zero (z t))
  let S₂ := univ.biUnion fun t => (Ideal.finite_factors (zne t)).toFinset
  let S := S₀ ∪ S₁ ∪ S₂
  have param (p : 𝓟) : ∃ a : (𝓞 k)⁰, ∃ h : 𝓘,
      (∀ σ : k →+* ℝ, 0 < σ (a.val : k)) ∧ span {a.val} = p.asIdeal * h ∧
      ∀ v : 𝓟, v.asIdeal ∣ h → v ∈ S := by
    let P : 𝓘⁰ := ⟨p.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr p.ne_bot⟩
    let C := (ClassGroup.mk0 P)⁻¹
    obtain ⟨y, hy, he⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp (hA C)
    let u : (𝓞 k)⁰ := ⟨y, mem_nonZeroDivisors_iff_ne_zero.mpr hy⟩
    let t : Z := ⟨sign u, u, rfl⟩
    refine ⟨u * z t, (A C).val * span {(z t).val}, ?_, ?_, ?_⟩
    · intro σ
      change 0 < σ ((y * (z t).val : 𝓞 k) : k)
      change 0 < σ ((y : k) * ((z t).val : k))
      rw [map_mul]
      have hy' : σ (y : k) ≠ 0 := (map_ne_zero σ).mpr (by exact_mod_cast hy)
      have hz' : σ ((z t).val : k) ≠ 0 :=
        (map_ne_zero σ).mpr (by exact_mod_cast nonZeroDivisors.coe_ne_zero (z t))
      have eqsign := congrFun (hz t) σ
      change decide (0 < σ ((z t).val : k)) = decide (0 < σ (y : k)) at eqsign
      by_cases h : 0 < σ (y : k)
      · exact mul_pos h (of_decide_eq_true (eqsign.trans (decide_eq_true h)))
      · have hn : ¬ 0 < σ ((z t).val : k) := of_decide_eq_false (eqsign.trans (decide_eq_false h))
        exact mul_pos_of_neg_of_neg (lt_of_le_of_ne (le_of_not_gt h) hy')
          (lt_of_le_of_ne (le_of_not_gt hn) hz')
    · change span {y * (z t).val} = _
      rw [← span_singleton_mul_span_singleton, ← he]
      change ((A C).val * p.asIdeal) * _ = _
      ac_rfl
    · intro v hv
      rcases v.prime.dvd_mul.mp hv with h | h
      · exact mem_union_left _ (mem_union_right _ (mem_biUnion.mpr
          ⟨C, mem_univ _, (Set.Finite.mem_toFinset _).mpr h⟩))
      · exact mem_union_right _ (mem_biUnion.mpr ⟨t, mem_univ _, (Set.Finite.mem_toFinset _).mpr h⟩)
  let y (p : 𝓟) := (param p).choose
  let x (p : 𝓘) : kˣ := if hp : Prime p then
    Units.mk0 ((y (HeightOneSpectrum.ofPrime hp)).val : k)
      (by exact_mod_cast nonZeroDivisors.coe_ne_zero _) else 1
  refine ⟨S, x, fun v hv => mem_union_left _ (mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hv)), ?_⟩
  intro p _
  obtain ⟨h, hpos, he, hs⟩ := (param p).choose_spec
  refine ⟨(y p).val, h, ?_, hpos, he, hs⟩
  simp only [x, p.prime, ↓reduceDIte, Units.val_mk0]
  rfl

end Masullo.QRH.MeanSquare.General
