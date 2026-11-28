import Masullo.QRH.MeanSquare.Family

/-!
# Products of two characters of the Eisenstein family

For good ideals `j, b, c`, the product `χ_{jb} χ_{jc}` agrees on every ideal with `χ_{bc}`
times the indicator of being prime to `j`, and also to the prime `λ` above three when both
`jb` and `jc` carry the ramified correction. This is identity (3) of the corrected
Lemma 7.2 (`gl-note/repair/lemma72-corrected.md`, §1), used in the initial estimate of
Goldmakher–Louvel, §4, after enlarging the rows to all ideals.
-/

noncomputable section

open NumberField Ideal

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

private lemma correctedQuadratic_eq {n : Ideal 𝓔} (hn : AwayFromSix n) (x : 𝓔) :
    correctedQuadratic hn x = quadraticResidue hn x *
      (if quadraticResidue hn (-1) = 1 then 1 else lambdaSign x) := by
  classical
  rw [quadraticResidue_apply hn (-1)]
  unfold correctedQuadratic
  split <;> simp

private lemma quadraticResidue_neg_one_sq {n : Ideal 𝓔} (hn : AwayFromSix n) :
    quadraticResidue hn (-1) ^ 2 = 1 :=
  quadraticResidue_sq hn (by
    rw [span_singleton_eq_top.mpr isUnit_neg_one, ← one_eq_top]; exact isCoprime_one_right)

private lemma quadraticResidue_neg_one_cases {n : Ideal 𝓔} (hn : AwayFromSix n) :
    quadraticResidue hn (-1) = 1 ∨ quadraticResidue hn (-1) = -1 := by
  have h := quadraticResidue_neg_one_sq hn
  rw [sq] at h
  exact mul_self_eq_one_iff.mp h

open Classical in
private lemma sq_quadraticResidue {n : Ideal 𝓔} (hn : AwayFromSix n) (x : 𝓔) :
    quadraticResidue hn x ^ 2 = if IsCoprime n (span {x}) then 1 else 0 := by
  split_ifs with h
  · exact quadraticResidue_sq hn h
  · have : quadraticResidue hn x = 0 := by
      by_contra h0; exact h ((quadraticResidue_ne_zero hn).mp h0)
    simp [this]

open Classical in
private lemma sq_lambdaSign (x : 𝓔) :
    lambdaSign x ^ 2 = if IsCoprime lambdaIdeal (span {x}) then 1 else 0 := by
  split_ifs with h
  · exact lambdaSign_sq h
  · have : lambdaSign x = 0 := by by_contra h0; exact h (lambdaSign_ne_zero_iff.mp h0)
    simp [this]

open Classical in
/-- Identity (3) of the corrected Lemma 7.2: `χ_{jb}(a) χ_{jc}(a) = χ_{bc}(a)` on ideals `a`
prime to `j`, and to `λ` when both `jb` and `jc` are odd on `-1`; the product vanishes on
the other ideals. No coprimality between `j`, `b` and `c` is assumed. -/
theorem quadraticIdealCharacter_mul_common {j b c : Ideal 𝓔} (hj : AwayFromSix j)
    (hb : AwayFromSix b) (hc : AwayFromSix c) (a : Ideal 𝓔) :
    quadraticIdealCharacter (hj.mul hb) a * quadraticIdealCharacter (hj.mul hc) a =
      quadraticIdealCharacter (hb.mul hc) a *
        (if IsCoprime a j ∧ (quadraticResidue (hj.mul hb) (-1) = -1 →
          quadraticResidue (hj.mul hc) (-1) = -1 → IsCoprime a lambdaIdeal) then 1 else 0) := by
  classical
  rcases eq_or_ne a 0 with h0 | ha
  · rw [h0, map_zero, map_zero, map_zero, zero_mul, zero_mul]
  have hx : span {generator a} = a := span_generator a
  set x := generator a
  rw [quadraticIdealCharacter_apply _ ha, quadraticIdealCharacter_apply _ ha,
    quadraticIdealCharacter_apply _ ha, correctedQuadratic_eq, correctedQuadratic_eq,
    correctedQuadratic_eq]
  rw [quadraticResidue_den_mul hj hb, quadraticResidue_den_mul hj hc,
    quadraticResidue_den_mul hb hc, quadraticResidue_den_mul hj hb (-1),
    quadraticResidue_den_mul hj hc (-1), quadraticResidue_den_mul hb hc (-1)]
  have hjx : IsCoprime a j ↔ IsCoprime j (span {x}) := by rw [← hx]; exact isCoprime_comm
  have hlx : IsCoprime a lambdaIdeal ↔ IsCoprime lambdaIdeal (span {x}) := by
    rw [← hx]; exact isCoprime_comm
  have ht := sq_quadraticResidue hj x
  have hσ := sq_lambdaSign x
  rw [← hjx] at ht
  rw [← hlx] at hσ
  generalize quadraticResidue hj x = t at ht ⊢
  generalize quadraticResidue hb x = u
  generalize quadraticResidue hc x = w
  generalize lambdaSign x = σ at hσ ⊢
  rcases quadraticResidue_neg_one_cases hj with hsj | hsj <;>
  rcases quadraticResidue_neg_one_cases hb with hsb | hsb <;>
  rcases quadraticResidue_neg_one_cases hc with hsc | hsc <;>
  simp only [hsj, hsb, hsc] <;> norm_num <;>
  by_cases hca : IsCoprime a j <;> by_cases hla : IsCoprime a lambdaIdeal <;>
  simp only [hca, hla, ite_true, ite_false, and_true, and_false] at ht hσ ⊢ <;>
  first
  | linear_combination (u * w) * ht
  | linear_combination (u * w * σ) * ht
  | linear_combination (u * w * σ ^ 2) * ht + (u * w) * hσ
  | linear_combination (u * w * σ ^ 2) * ht

/-- The element character behind `quadraticIdealCharacter` has period `quadraticConductor n`,
as needed for Poisson summation in residue classes modulo the conductor. -/
theorem correctedQuadratic_congr {n : Ideal 𝓔} (hn : AwayFromSix n) {x y : 𝓔}
    (h : x - y ∈ quadraticConductor n) : correctedQuadratic hn x = correctedQuadratic hn y := by
  classical
  rw [correctedQuadratic_eq, correctedQuadratic_eq]
  unfold quadraticConductor at h
  split_ifs at h with hs
  · rw [quadraticResidue_congr hn h, quadraticResidue_apply hn (-1)]
    simp only [hs, ite_true]
  · have hn' : x - y ∈ n := (Ideal.mul_le_inf.trans inf_le_left) h
    have hl : x - y ∈ lambdaIdeal := (Ideal.mul_le_inf.trans inf_le_right) h
    rw [quadraticResidue_congr hn hn', quadraticResidue_apply hn (-1),
      lambdaSign_congr (Ideal.mem_span_singleton.mp hl)]

end Masullo.QRH.MeanSquare
