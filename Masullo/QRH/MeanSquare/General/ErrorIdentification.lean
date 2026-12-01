import Masullo.QRH.MeanSquare.General.RowBlocks

/-! # Identification of the retained divisor terms with the kernels of [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4") -/

noncomputable section

open Classical NumberField Ideal Finset

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
variable {s : Ideal (𝓞 k)} {H : Ideal (𝓞 k) → Ideal (𝓞 k) → ℂ} {Q : ErrorBlock s H}

namespace ErrorBlock.FixedGcdData

variable (D : FixedGcdData Q)

/-- A dual error for one pair on one row block before the outer divisor
sum. Its secondary sum is inside the divisor sum, as in [(8)](../../../../docs/gl-sieve/report.md#eq-8 "Report, §4"). -/
def dualPairPiece (i : FixedGcdError) (Ψ : 𝓘 → ℂ) (p : 𝓘 × 𝓘) (e d : 𝓘) : ℂ :=
  let F : ℝ := absNorm (p.1*p.2)
  let E : ℝ := absNorm e
  ∑ a ∈ Q.rows, Ψ (e*d*a) * (D.M/(E*√F) : ℝ) *
    ∑ r ∈ idealDivisors (p.1*p.2), mu r * retainedTerm (k := k) i D.aW D.c₁ D.J₁ (absNorm r)
      (√(E*F/(D.M*((absNorm d : ℝ)*absNorm a)))) (D.lowerCut i e) (D.upperCut i e) D.Lsec

theorem dualPiece_sum (i : FixedGcdError) (hi : i.dual = true)
    (Ψ : 𝓘 × 𝓘 → 𝓘 → ℂ) (e d : 𝓘) :
    D.dualArithmeticPiece i Ψ e d = ∑ p ∈ coprimePairs s Q.P,
      D.w p.1 * star (D.w p.2) * D.dualPairPiece i (Ψ p) p e d := by
  unfold dualArithmeticPiece dualPairPiece
  simp_rw [mul_sum]
  cases i <;> try contradiction
  case dualSecondary =>
    simp only [↓reduceIte,region,DivisorRange.contains,retainedTerm]
    rw [sum_comm (s := secondaryIndices k D.Lsec) (t := Q.rows)]
    rw [sum_comm (s := coprimePairs s Q.P) (t := Q.rows)]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    by_cases hr : D.lowerCut .dualSecondary e < absNorm r ∧ (absNorm r : ℝ) ≤ D.upperCut .dualSecondary e
    · simp [hr, mul_sum, mul_assoc]
    · simp [hr]
  all_goals
    simp only [reduceCtorEq, ↓reduceIte, sum_singleton,region,DivisorRange.contains,retainedTerm]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    apply sum_congr rfl
    intro a _
    apply sum_congr rfl
    intro r _
    split_ifs <;> simp_all
    ring

/-- A direct error for one pair, with the gcd condition on the row and the
single divisor of sgbc. -/
def directPairPiece (secondary : Bool) (Ψ : 𝓘 → ℂ) (p : 𝓘 × 𝓘) : ℂ :=
  let i := if secondary then FixedGcdError.directSecondary else .directExcess
  ∑ a ∈ (Q.directRows D.g).rows, Ψ a * ∑ r ∈ idealDivisors ((s*D.g)*(p.1*p.2)),
    mu r * retainedTerm (k := k) i D.aW 0 D.J₀ (absNorm r) (√(D.M/absNorm a))
      (D.lowerCut i 1) (D.upperCut i 1) D.Lsec

theorem directPiece_sum (secondary : Bool) (Ψ : 𝓘 × 𝓘 → 𝓘 → ℂ) :
    D.directArithmeticError secondary Ψ = ∑ p ∈ coprimePairs s Q.P,
      D.w p.1*star (D.w p.2)*D.directPairPiece secondary (Ψ p) p := by
  unfold directArithmeticError directPairPiece
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [mul_sum]
  apply sum_congr rfl
  intro a _
  cases secondary <;> simp only [Bool.false_eq_true,↓reduceIte,region,DivisorRange.contains,retainedTerm,
    mul_assoc]
  simp only [mul_comm D.aW]

/-- The same row block and the same pair character are used for both the
cutoff expansion and the estimate [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4"). -/
def pairError (i : FixedGcdError) (Ψ : 𝓘 → ℂ) (p : 𝓘 × 𝓘) : ℂ :=
  if i.dual then ∑ e ∈ idealDivisors (s*D.g), ∑ d ∈ idealDivisors s,
    mu e * D.dualPairPiece i Ψ p e d
  else D.directPairPiece i.secondary Ψ p

theorem arithmeticError_eq_pairError (i : FixedGcdError) (Ψ : 𝓘 × 𝓘 → 𝓘 → ℂ) :
    D.arithmeticError i Ψ = ∑ p ∈ coprimePairs s Q.P, D.w p.1*star (D.w p.2)*D.pairError i (Ψ p) p := by
  unfold arithmeticError pairError
  by_cases hi : i.dual = true
  · simp_rw [ite_eq_left hi, D.dualPiece_sum i hi]
    simp only [mul_sum]
    rw [sum_comm (s := coprimePairs s Q.P) (t := idealDivisors (s*D.g))]
    apply sum_congr rfl
    intro e _
    rw [sum_comm (s := coprimePairs s Q.P) (t := idealDivisors s)]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro p _
    ring
  · simpa [hi] using D.directPiece_sum i.secondary Ψ

end ErrorBlock.FixedGcdData
end Masullo.QRH.MeanSquare.General
