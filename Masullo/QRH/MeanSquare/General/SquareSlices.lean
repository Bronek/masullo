import Masullo.QRH.MeanSquare.General.SquareDecomposition
import Masullo.QRH.MeanSquare.General.SquareTruncation

/-! # The square sums on the two sides of the squarefree-part cutoff -/

noncomputable section

open Classical NumberField Ideal Finset

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
local notation "NZ" => {v : 𝓘 // v ≠ 0}

omit [NumberField k] in
/-- Primitivity is only needed to supply the conductor. On every nonzero square,
a quadratic ray character equals the coprimality indicator of that conductor. -/
theorem ray_square_indicator {f : 𝓘} {Ψ : 𝓘 →*₀ ℂ} (hr : IsRayCharacter f Ψ)
    (hq : ∀ a, Ψ a = 0 ∨ Ψ a^2 = 1) (v : NZ) :
    Ψ v.val^2 = if IsCoprime v.val f then 1 else 0 := by
  split_ifs with h
  · exact (hq _).resolve_left ((hr.2.1 _).mpr ⟨v.prop,h⟩)
  · have he : Ψ v.val = 0 := by
      by_contra hn
      exact h (((hr.2.1 _).mp hn).2)
    simp [he]

/-- One term of the finite head after splitting off the square. The outer
coprimality condition is trivial on the dual side, where m = 1. -/
def squareSlice (W H : ℝ → ℂ) (i : Bool) (Ψ : 𝓘 →*₀ ℂ) (f m : 𝓘) (X : ℝ) (d a : 𝓘) : ℂ :=
  if IsCoprime (d*a) m then
    Ψ (d*a) * ∑' v : NZ, if IsCoprime v.val (m*f) then
      squareWeight W H i (absNorm v.val / √(X / (absNorm (d*a) : ℝ))) else 0
  else 0

/-- The first dual sum and the subtracted direct sum have identical square
decompositions. The scale is sqrt(X/N(da)) and the square avoids mf. -/
theorem squareHead_eq {s f : 𝓘} (hs : Squarefree s) (m : 𝓘)
    (Ψ : 𝓘 →*₀ ℂ) (hr : IsRayCharacter f Ψ) (hq : ∀ a, Ψ a = 0 ∨ Ψ a^2 = 1)
    (W H : ℝ → ℂ) (i : Bool) {X : ℝ} (hX : 0 < X)
    (A : Finset 𝓘) (hA : ∀ a ∈ A, Squarefree a ∧ IsCoprime a s)
    (hF : Summable fun j : NZ => Ψ j.val * (if i then H else W) (absNorm j.val/X)) :
    (∑' j : NZ, if goodSquarefreePart hs j ∈ A then
      (if IsCoprime j.val m then Ψ j.val * (if i then H else W) (absNorm j.val/X) else 0) else 0) =
      ∑ d ∈ idealDivisors s, ∑ a ∈ A, squareSlice W H i Ψ f m X d a := by
  let F (j : 𝓘) := if IsCoprime j m then Ψ j * (if i then H else W) (absNorm j/X) else 0
  have hsum : Summable fun j : NZ => F j.val :=
    Summable.of_norm_bounded hF.norm fun j => by dsimp only [F]; split_ifs <;> simp <;> positivity
  rw [tsum_squarefree_head hs A hA F hsum]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro a ha
  have hd₀ := ne_zero_of_dvd_ne_zero hs.ne_zero ((mem_idealDivisors hs.ne_zero).mp hd)
  have hda : 0 < (absNorm (d*a) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr (mul_ne_zero hd₀ (hA a ha).1.ne_zero))
  have he (v : 𝓘) : (absNorm v / √(X/(absNorm (d*a) : ℝ)))^2 = (absNorm (d*a*v^2) : ℝ)/X := by
    rw [div_pow, Real.sq_sqrt (div_nonneg hX.le hda.le), map_mul absNorm (d*a), map_pow, Nat.cast_mul, Nat.cast_pow]
    field_simp
  unfold squareSlice
  split_ifs with hdm
  · rw [← tsum_mul_left]
    apply tsum_congr
    intro v
    simp only [F, IsCoprime.mul_left_iff, hdm, true_and, map_mul Ψ, map_pow Ψ,
      ray_square_indicator hr hq v, IsCoprime.mul_right_iff, squareWeight, he,
      show IsCoprime (v.val^2) m ↔ IsCoprime v.val m by rw [sq, IsCoprime.mul_left_iff, and_self]]
    by_cases hm : IsCoprime v.val m <;> by_cases hf : IsCoprime v.val f <;> simp [hm,hf]
  · simp only [F, IsCoprime.mul_left_iff, hdm, false_and, ↓reduceIte, tsum_zero]

/-- The integral, constant and secondary terms of a single head slice after [(8)](../../../../docs/gl-sieve/report.md#eq-8 "Report, §4").
The error is uniform in d and a and carries only the divisor count of mf. -/
theorem squareSlice_truncation {W H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (summ : SquareWeightSummation k W H J) (i : Bool) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (Ψ : 𝓘 →*₀ ℂ) (f m d a : 𝓘), Squarefree (m*f) →
      ∀ X Ξ Y Z L : ℝ, let V := √(X/(absNorm (d*a) : ℝ))
      0 < V → 1 ≤ Ξ → Y*Ξ ≤ V → V*Ξ ≤ Z → Ξ*Z ≤ L*V →
      ‖squareSlice W H i Ψ f m X d a -
        (if IsCoprime (d*a) m then Ψ (d*a) * ∑ r ∈ idealDivisors (m*f), mu r *
          cutSquareTerm (k := k) (halfMoment k W) (zeroResidue k W i) (J i) (absNorm r) V Y Z L
        else 0)‖ ≤ ‖Ψ (d*a)‖ * (idealDivisors (m*f)).card * (C/Ξ^(n+1)) := by
  obtain ⟨C,hC,h⟩ := coprimeSquareTruncation summ i n
  refine ⟨C,hC,?_⟩
  intro Ψ f m d a hmf X Ξ Y Z L V hV hΞ hY hZ hL
  simp only [squareSlice]
  split_ifs
  · rw [← mul_sub, norm_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h _ hmf V Ξ Y Z L hV hΞ hY hZ hL) (norm_nonneg _)
  · simp only [sub_self, norm_zero]
    positivity

end Masullo.QRH.MeanSquare.General
