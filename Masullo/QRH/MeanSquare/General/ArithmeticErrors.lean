import Masullo.QRH.MeanSquare.General.FiveErrors

/-! # The five finite kernels on the original ordered column pairs -/

noncomputable section

open Classical NumberField Ideal Finset

namespace Masullo.QRH.MeanSquare.General.ErrorBlock.FixedGcdData

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
variable {s : Ideal (𝓞 k)} {H : Ideal (𝓞 k) → Ideal (𝓞 k) → ℂ} {Q : ErrorBlock s H}
variable (D : FixedGcdData Q)

/-- `E₄` or `E₅` on the direct rows, with the original single divisor of `sgbc`. -/
def directArithmeticError (secondary : Bool) (Ψ : 𝓘 × 𝓘 → 𝓘 → ℂ) : ℂ :=
  let i := if secondary then FixedGcdError.directSecondary else .directExcess
  ∑ a ∈ (Q.directRows D.g).rows, ∑ p ∈ coprimePairs s Q.P,
    D.w p.1 * star (D.w p.2) * Ψ p a *
    ∑ d ∈ idealDivisors ((s*D.g)*(p.1*p.2)), mu d *
      (if (D.region i 1).contains (absNorm d) then
        let t := √(D.M/absNorm a)/(absNorm d : ℝ)
        (t : ℂ) * (if secondary then ∑ j ∈ secondaryIndices k D.Lsec, D.J₀ (t*absNorm j) else D.aW)
      else 0)

private lemma commute_outer {ι κ τ : Type*} (E : Finset ι) (A : Finset κ) (P : Finset τ)
    (μ : ι → ℂ) (F : ι → κ → τ → ℂ) :
    (∑ e ∈ E, μ e * ∑ a ∈ A, ∑ p ∈ P, F e a p) =
      ∑ a ∈ A, ∑ p ∈ P, ∑ e ∈ E, μ e * F e a p := by
  simp_rw [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_comm

/-- Direct divisor allocation on the support of the two column coefficients. -/
theorem directArithmeticError_eq (secondary : Bool) (Ψ : 𝓘 × 𝓘 → 𝓘 → ℂ)
    (support : ∀ p ∈ coprimePairs s Q.P, D.w p.1 ≠ 0 → D.w p.2 ≠ 0 → IsCoprime (s*D.g) (p.1*p.2))
    (pair : ∀ a ∈ (Q.directRows D.g).rows, ∀ p ∈ coprimePairs s Q.P,
      D.w p.1 ≠ 0 → D.w p.2 ≠ 0 → Ψ p a = H a p.1 * H a p.2) :
    D.directArithmeticError secondary Ψ = D.error (if secondary then .directSecondary else .directExcess) := by
  cases secondary <;>
    simp only [directArithmeticError, Bool.false_eq_true, ↓reduceIte, error, firstDivisors, FixedGcdError.dual,
      sum_singleton, piece, restricted, pow_one] <;>
    rw [commute_outer] <;>
    apply sum_congr rfl <;> intro a ha <;> apply sum_congr rfl <;> intro p hp
  all_goals
    by_cases hb : D.w p.1 = 0
    · simp [hb]
    by_cases hc : D.w p.2 = 0
    · simp [hc]
    obtain ⟨hp',-⟩ := mem_filter.mp hp
    obtain ⟨hb',hc'⟩ := mem_product.mp hp'
    have hbc := mul_ne_zero ((mem_shell Q.posP.le).mp hb').2.2.1.ne_zero ((mem_shell Q.posP.le).mp hc').2.2.1.ne_zero
    rw [pair a ha p hp hb hc, sum_mu_coprime_split (mul_ne_zero D.goodS.ne_zero D.goodG.ne_zero) hbc (support p hp hb hc)]
    rw [mul_sum]
    apply sum_congr rfl
    intro e he
    rw [mul_left_comm]
    congr 1
    congr 1
    apply sum_congr rfl
    intro d hd
    congr 1
    simp only [map_mul, Nat.cast_mul, region, upperCut, lowerCut, scale, FixedGcdError.dual, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> try rfl
  · push_cast
    ring
  · have heq (j : 𝓘) : √(D.M/(absNorm a : ℝ))/((absNorm e : ℝ)*absNorm d)*absNorm j =
        √(D.M/(absNorm a : ℝ))*absNorm j/((absNorm e : ℝ)*absNorm d) := by ring
    simp_rw [heq]
    push_cast
    ring

/-- One dual divisor and bad-prime part in the first three errors. The conductor
in the functional equation is the norm of the reduced product `bc`. -/
def dualArithmeticPiece (i : FixedGcdError) (Ψ : 𝓘 × 𝓘 → 𝓘 → ℂ) (e a₁ : 𝓘) : ℂ :=
  let js := if i = .dualSecondary then secondaryIndices k D.Lsec else {1}
  let E : ℝ := absNorm e
  ∑ j ∈ js, ∑ a ∈ Q.rows, ∑ p ∈ coprimePairs s Q.P, ∑ d ∈ idealDivisors (p.1*p.2),
    let F : ℝ := absNorm (p.1*p.2)
    let V := √(E*F/(D.M*(absNorm a₁*absNorm a)))
    let t := V/(absNorm d : ℝ)
    if (D.region i e).contains (absNorm d) then
      D.w p.1 * star (D.w p.2) * Ψ p (e*a₁*a) * (D.M/(E*√F) : ℝ) * mu d *
        (match i with
        | .dualExcess => D.aW * (t : ℂ)
        | .dualConstant => -D.c₁
        | _ => (t : ℂ) * D.J₁ (t*absNorm j))
    else 0

private lemma poissonScale_mul {M E F A : ℝ} (hM : 0 < M) (hE : 0 < E) (hF : 0 < F) (hA : 0 < A) :
    M/(E*√F) * √(E*F/(M*A)) = √(M/A)/√E := by
  rw [Real.sqrt_div (mul_nonneg hE.le hF.le), Real.sqrt_mul hE.le, Real.sqrt_mul hM.le, Real.sqrt_div hM.le]
  have h₁ := Real.sq_sqrt hM.le
  have h₂ := Real.sq_sqrt hE.le
  have h₃ := Real.sqrt_pos.mpr hF
  have h₄ := Real.sqrt_pos.mpr hA
  have h₅ := Real.sqrt_pos.mpr hM
  have h₆ := Real.sqrt_pos.mpr hE
  field_simp
  ring_nf
  simp [h₁, h₂, mul_comm]

private lemma pos_norm {a : 𝓘} (ha : a ≠ 0) : 0 < (absNorm a : ℝ) := by
  exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr ha)

/-- The dual arithmetic kernels become the separated kernels on applying [(2)](../../../../docs/gl-sieve/report.md#eq-2 "Report, §2")
on the support of the coefficients. -/
theorem dualArithmeticPiece_eq (i : FixedGcdError) (hi : i.dual = true)
    (Ψ : 𝓘 × 𝓘 → 𝓘 → ℂ) {e a₁ : 𝓘} (he : e ≠ 0) (h₁ : a₁ ≠ 0)
    (pair : ∀ a ∈ Q.rows, ∀ p ∈ coprimePairs s Q.P, D.w p.1 ≠ 0 → D.w p.2 ≠ 0 →
      Ψ p (e*a₁*a) = (D.θ (e*a₁) p.1 * H a p.1) * (D.θ (e*a₁) p.2 * H a p.2)) :
    D.dualArithmeticPiece i Ψ e a₁ = D.piece i e a₁ := by
  cases i <;> try contradiction
  all_goals
    simp only [dualArithmeticPiece, reduceCtorEq, ↓reduceIte, sum_singleton, piece, restricted, coupled, mul_sum,
      pow_one, pow_zero, div_one, v, v', one_mul]
  case dualSecondary =>
    apply sum_congr rfl
    intro j hj
    have hj₀ := (Finset.mem_erase.mp hj).1
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro d hd
    obtain ⟨hb,hc⟩ := mem_product.mp (mem_filter.mp hp).1
    have hb₀ := ((mem_shell Q.posP.le).mp hb).2.2.1.ne_zero
    have hc₀ := ((mem_shell Q.posP.le).mp hc).2.2.1.ne_zero
    have ha₀ := ((mem_cutoff (by have := D.posB; positivity)).mp (Q.subset ha)).2.1.ne_zero
    have hd₀ := ne_zero_of_dvd_ne_zero (mul_ne_zero hb₀ hc₀) ((mem_idealDivisors (mul_ne_zero hb₀ hc₀)).mp hd)
    have scale := poissonScale_mul D.posM (pos_norm he) (pos_norm (mul_ne_zero hb₀ hc₀)) (mul_pos (pos_norm h₁) (pos_norm ha₀))
    have hjval := Q.secondaryScale_on_shell D.posM (pos_norm he) (pos_norm h₁) ha₀ hd₀ hj₀ hb hc
    rw [hjval, show (absNorm j : ℝ)*_ / absNorm d =
      √((absNorm e : ℝ)*absNorm (p.1*p.2)/(D.M*(absNorm a₁*absNorm a)))/absNorm d*absNorm j by ring]
    split_ifs
    · by_cases hwb : D.w p.1 = 0
      · simp [hwb]
      by_cases hwc : D.w p.2 = 0
      · simp [hwc]
      rw [pair a ha p hp hwb hwc]
      have heq := congrArg Complex.ofReal scale
      push_cast at heq ⊢
      linear_combination (D.w p.1 * star (D.w p.2) * D.θ (e*a₁) p.1 * D.θ (e*a₁) p.2 *
        H a p.1 * H a p.2 * mu d / (absNorm d : ℂ) *
        D.J₁ (√((absNorm e : ℝ)*absNorm (p.1*p.2)/(D.M*(absNorm a₁*absNorm a)))/absNorm d*absNorm j)) * heq
    · ring
  all_goals
    apply sum_congr rfl
    intro a ha
    apply sum_congr rfl
    intro p hp
    apply sum_congr rfl
    intro d hd
    obtain ⟨hb,hc⟩ := mem_product.mp (mem_filter.mp hp).1
    have hb₀ := ((mem_shell Q.posP.le).mp hb).2.2.1.ne_zero
    have hc₀ := ((mem_shell Q.posP.le).mp hc).2.2.1.ne_zero
    have ha₀ := ((mem_cutoff (by have := D.posB; positivity)).mp (Q.subset ha)).2.1.ne_zero
    split_ifs <;> try (solve | ring)
    by_cases hwb : D.w p.1 = 0
    · simp [hwb]
    by_cases hwc : D.w p.2 = 0
    · simp [hwc]
    rw [pair a ha p hp hwb hwc]
  · have heq := congrArg Complex.ofReal (poissonScale_mul D.posM (pos_norm he) (pos_norm (mul_ne_zero hb₀ hc₀)) (mul_pos (pos_norm h₁) (pos_norm ha₀)))
    push_cast at heq ⊢
    linear_combination (D.w p.1 * star (D.w p.2) * D.θ (e*a₁) p.1 * D.θ (e*a₁) p.2 *
      H a p.1 * H a p.2 * mu d / (absNorm d : ℂ) * D.aW) * heq
  · simp only [map_mul, Nat.cast_mul, Real.sqrt_mul (pos_norm hb₀).le]
    push_cast
    ring

/-- The five terms in [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4") before separating the column characters or
allocating the divisors of `sgbc`. -/
def arithmeticError (i : FixedGcdError) (Ψ : 𝓘 × 𝓘 → 𝓘 → ℂ) : ℂ :=
  if i.dual then ∑ e ∈ idealDivisors (s*D.g), ∑ a₁ ∈ idealDivisors s, mu e * D.dualArithmeticPiece i Ψ e a₁
  else D.directArithmeticError i.secondary Ψ

/-- [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4") on the original arithmetic kernels. The support condition expresses
that `gb` and `gc` came from squarefree good columns. The character identity is
[(2)](../../../../docs/gl-sieve/report.md#eq-2 "Report, §2") on this support and includes the signs at divisors of `sg`. -/
theorem arithmeticFixedGcdEstimate (hH : MultiplicativeEntries s H) (i : FixedGcdError)
    (Ψ : 𝓘 × 𝓘 → 𝓘 → ℂ)
    (support : ∀ p ∈ coprimePairs s Q.P, D.w p.1 ≠ 0 → D.w p.2 ≠ 0 → IsCoprime (s*D.g) (p.1*p.2))
    (unit : ∀ b, D.θ 1 b = 1)
    (pair : ∀ h a, a ∈ Q.rows → ∀ p ∈ coprimePairs s Q.P, D.w p.1 ≠ 0 → D.w p.2 ≠ 0 →
      Ψ p (h*a) = (D.θ h p.1 * H a p.1) * (D.θ h p.2 * H a p.2))
    {R W : ℝ} (hR : 1 ≤ R) (hΞR : D.Ξ ≤ R) (hW : 0 ≤ W)
    (hm : ∀ e ∈ idealDivisors (s*D.g), ∀ m ∈ Q.scales, ∀ n ∈ Q.scales,
      (D.region i e).meets (if i.dual then 1 else absNorm e) (divisorScale m n) →
      D.weight i e m n * Q.geom m n ≤ W) :
    ‖D.arithmeticError i Ψ‖ ≤ (2*Q.C*D.kernelConstant) *
      (if i.dual then (2:ℝ)^(UniqueFactorizationMonoid.normalizedFactors s).toFinset.card else 1) *
      (idealDivisors (s*D.g)).card * (Nat.size ⌊2*Q.P⌋₊ : ℝ)^2 * Q.T^2 *
      D.secondaryLoss i R * Q.energy D.w * W := by
  suffices hh : D.arithmeticError i Ψ = D.error i by
    rw [hh]
    exact D.fixedGcdEstimate hH i hR hΞR hW hm
  unfold arithmeticError
  split_ifs with hd
  · unfold error
    simp only [firstDivisors, hd, ↓reduceIte]
    apply sum_congr rfl
    intro e he
    apply sum_congr rfl
    intro a₁ h₁
    rw [D.dualArithmeticPiece_eq i hd Ψ
      (ne_zero_of_dvd_ne_zero (mul_ne_zero D.goodS.ne_zero D.goodG.ne_zero)
        ((mem_idealDivisors (mul_ne_zero D.goodS.ne_zero D.goodG.ne_zero)).mp he))
      (ne_zero_of_dvd_ne_zero D.goodS.ne_zero ((mem_idealDivisors D.goodS.ne_zero).mp h₁)) (pair (e*a₁))]
  · have he := D.directArithmeticError_eq i.secondary Ψ support (fun a ha p hp hw hw' => by
      simpa only [one_mul, unit] using pair 1 a (mem_filter.mp ha).1 p hp hw hw')
    cases i <;> first | contradiction | exact he

end Masullo.QRH.MeanSquare.General.ErrorBlock.FixedGcdData
