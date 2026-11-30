import Masullo.QRH.MeanSquare.General.CutoffIdentity

/-! # The half-moment and the five retained divisor ranges -/

noncomputable section
open Classical Ideal NumberField Finset

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)

/-- Summation over the finite squarefree factors in one head. -/
def headSum (s m : 𝓘) (K : ℝ) (Ψ : 𝓘 →*₀ ℂ) (G : 𝓘 → 𝓘 → ℂ) : ℂ :=
  ∑ d ∈ idealDivisors s, ∑ a ∈ sieveIdeals s K, if IsCoprime (d*a) m then Ψ (d*a)*G d a else 0

/-- The common half-moment after completing the integral sum over all divisors. -/
def integralHead (s m f : 𝓘) (X K : ℝ) (Ψ : 𝓘 →*₀ ℂ) (A : ℂ) : ℂ :=
  headSum s m K Ψ fun d a => A * (√(X/(absNorm (d*a) : ℝ)) : ℂ) * eulerPhi (m*f)

/-- Divisor summand for the excess integral, negative constant, or secondary transform.
The thresholds are independent of the two columns on a dyadic row block. -/
def retainedTerm (i : FixedGcdError) (A c : ℂ) (J : ℝ → ℂ) (r V Y Z L : ℝ) : ℂ :=
  let t := V/r
  match i with
  | .dualExcess | .directExcess => if Z < r then A*(t : ℂ) else 0
  | .dualConstant => if r ≤ Z then -c else 0
  | .dualSecondary | .directSecondary => if Y < r ∧ r ≤ Z then
      (t : ℂ)*∑ j ∈ ErrorBlock.secondaryIndices k L, J (t*absNorm j) else 0

def errorHead (s m f : 𝓘) (X K : ℝ) (Ψ : 𝓘 →*₀ ℂ) (i : FixedGcdError)
    (A c : ℂ) (J : ℝ → ℂ) (Y Z : 𝓘 → 𝓘 → ℝ) (L : ℝ) : ℂ :=
  headSum s m K Ψ fun d a => ∑ r ∈ idealDivisors (m*f), mu r *
    retainedTerm (k := k) i A c J (absNorm r) (√(X/(absNorm (d*a) : ℝ))) (Y d a) (Z d a) L

def excessIndex (dual : Bool) : FixedGcdError := if dual then .dualExcess else .directExcess

def secondaryIndex (dual : Bool) : FixedGcdError := if dual then .dualSecondary else .directSecondary

private theorem cutSquareTerm_eq (dual : Bool) (A c : ℂ) (J : ℝ → ℂ) (r V Y Z L : ℝ)
    (hc : dual = false → c = 0) :
    cutSquareTerm (k := k) A c J r V Y Z L =
      A*(V/r : ℝ) - retainedTerm (k := k) (excessIndex dual) A c J r V Y Z L -
        (if dual then retainedTerm (k := k) .dualConstant A c J r V Y Z L else 0) +
        retainedTerm (k := k) (secondaryIndex dual) A c J r V Y Z L := by
  cases dual <;> by_cases hZ : r ≤ Z <;> by_cases hY : Y < r <;>
    simp [cutSquareTerm,retainedTerm,excessIndex,secondaryIndex,hZ,hY,lt_iff_not_ge, hc]

private lemma sum_cutSquareTerm (dual : Bool) (A c : ℂ) (J : ℝ → ℂ) (l : 𝓘) (V Y Z L : ℝ)
    (hc : dual = false → c = 0) :
    let E := fun i => ∑ r ∈ idealDivisors l, mu r * retainedTerm (k := k) i A c J (absNorm r) V Y Z L
    (∑ r ∈ idealDivisors l, mu r * cutSquareTerm (k := k) A c J (absNorm r) V Y Z L) =
      A*(V : ℂ)*eulerPhi l - E (excessIndex dual) -
        (if dual then E .dualConstant else 0) + E (secondaryIndex dual) := by
  intro E
  have integral : A*(V : ℂ)*eulerPhi l = ∑ r ∈ idealDivisors l, mu r*(A*(V/(absNorm r : ℝ) : ℝ)) := by
    simp only [eulerPhi,mul_sum,invNorm_apply,Complex.ofReal_div,Complex.ofReal_inv]
    apply sum_congr rfl
    intro r _
    ring
  rw [integral]
  dsimp only [E]
  cases dual <;> simp only [↓reduceIte, Bool.false_eq_true, sub_zero] <;>
    simp only [← sum_sub_distrib, ← sum_add_distrib] <;> apply sum_congr rfl <;> intro r _
  · rw [cutSquareTerm_eq false A c J _ V Y Z L hc]
    simp only [Bool.false_eq_true,↓reduceIte,sub_zero,mul_add,mul_sub]
  · rw [cutSquareTerm_eq true A c J _ V Y Z L hc]
    simp only [↓reduceIte,mul_add,mul_sub]

/-- Approximate one direct or dual head with its integral and its signed
retained errors. The tail bound accumulates every square truncation across
both finite coordinates and is uniform in the thresholds at individual rows. -/
theorem squareHead_expansion {W H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (summ : SquareWeightSummation k W H J) (i : Bool) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (s m f : 𝓘) (Ψ : 𝓘 →*₀ ℂ), (∀ j, ‖Ψ j‖ ≤ 1) →
      Squarefree (m*f) → ∀ (X K Ξ L : ℝ) (Y Z : 𝓘 → 𝓘 → ℝ), 1 ≤ Ξ →
      (∀ d ∈ idealDivisors s, ∀ a ∈ sieveIdeals s K, let V := √(X/(absNorm (d*a) : ℝ))
        0 < V ∧ Y d a * Ξ ≤ V ∧ V*Ξ ≤ Z d a ∧ Ξ*Z d a ≤ L*V) →
      let A := halfMoment k W
      let E := fun t => errorHead s m f X K Ψ t A (zeroResidue k W i) (J i) Y Z L
      ‖squareHead W H i Ψ f m s X K - (integralHead s m f X K Ψ A - E (excessIndex i) -
        (if i then E .dualConstant else 0) + E (secondaryIndex i))‖ ≤
        (idealDivisors s).card * (sieveIdeals s K).card * ((idealDivisors (m*f)).card * (C/Ξ^(n+1))) := by
  obtain ⟨C,hC,h⟩ := squareSlice_truncation summ i n
  refine ⟨C,hC,?_⟩
  intro s m f Ψ hΨ hmf X K Ξ L Y Z hΞ ranges A E
  let V (d a : 𝓘) := √(X/(absNorm (d*a) : ℝ))
  let G (d a : 𝓘) := ∑ r ∈ idealDivisors (m*f), mu r * cutSquareTerm (k := k)
    A (zeroResidue k W i) (J i) (absNorm r) (V d a) (Y d a) (Z d a) L
  have he (d a : 𝓘) := sum_cutSquareTerm i A (zeroResidue k W i) (J i) (m*f)
    (V d a) (Y d a) (Z d a) L (fun hi => by simp [zeroResidue,hi])
  have comb : headSum s m K Ψ G = integralHead s m f X K Ψ A - E (excessIndex i) -
      (if i then E .dualConstant else 0) + E (secondaryIndex i) := by
    dsimp only [E,integralHead,errorHead,headSum]
    cases i <;> simp only [Bool.false_eq_true,↓reduceIte,sub_zero] <;>
      simp only [← sum_add_distrib, ← sum_sub_distrib] <;> apply sum_congr rfl <;>
      intro d _ <;> apply sum_congr rfl <;> intro a _ <;>
      rw [show G d a = _ from he d a] <;>
      split_ifs <;> simp_all only [V, Bool.false_eq_true, ↓reduceIte, mul_sub, mul_add, sub_zero,
        add_zero]
    contradiction
  rw [← comb]
  unfold squareHead headSum
  simp only [← sum_sub_distrib]
  let bound := ((idealDivisors (m*f)).card : ℝ) * (C/Ξ^(n+1))
  calc _ ≤ ∑ d ∈ idealDivisors s, ∑ a ∈ sieveIdeals s K, bound := by
             apply (norm_sum_le _ _).trans
             apply sum_le_sum
             intro d hd
             apply (norm_sum_le _ _).trans
             apply sum_le_sum
             intro a ha
             obtain ⟨hV,hY,hZ,hL⟩ := ranges d hd a ha
             apply (h Ψ f m d a hmf X Ξ (Y d a) (Z d a) L hV hΞ hY hZ hL).trans
             rw [mul_assoc]
             exact mul_le_of_le_one_left (by positivity) (hΨ _)
       _ = _ := by simp only [sum_const,nsmul_eq_mul,bound]; ring

end Masullo.QRH.MeanSquare.General
