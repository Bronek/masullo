import Masullo.QRH.MeanSquare.General.HeadExpansion

/-! # Cancellation of the half-moments of the two actual square heads -/

noncomputable section

open Classical NumberField Ideal Finset UniqueFactorizationMonoid

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)

/-- The square-root scale makes the two finite coordinates multiplicative.
Each coprimality restriction now involves a single coordinate. -/
theorem integralHead_eq (s m f : 𝓘) (X K : ℝ) (hX : 0 ≤ X) (Ψ : 𝓘 →*₀ ℂ) (A : ℂ) :
    integralHead s m f X K Ψ A = A*(√X : ℂ)*eulerPhi (m*f) *
      (∑ d ∈ (idealDivisors s).filter (IsCoprime · m), halfChar Ψ d) *
      ∑ a ∈ (sieveIdeals s K).filter (IsCoprime · m), halfChar Ψ a := by
  unfold integralHead headSum
  simp only [sum_filter, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro d _
  rw [IsCoprime.mul_left_iff, Real.sqrt_div hX, map_mul absNorm, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
  by_cases hd : IsCoprime d m <;> by_cases ha : IsCoprime a m <;>
    simp only [hd,ha,and_self,and_false,false_and,↓reduceIte,mul_zero,zero_mul,halfChar_apply,invSqrtNorm_apply,
      map_mul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_inv]
  ring

theorem directDivisors {s g : 𝓘} (hs : s ≠ 0) :
    (idealDivisors s).filter (IsCoprime · (s*g)) = {1} := by
  ext d
  rw [mem_filter,mem_idealDivisors hs,mem_singleton]
  constructor
  · rintro ⟨hd,hc⟩
    exact (by simpa only [isUnit_iff_eq_one] using
      isCoprime_self.mp (hc.of_mul_right_left.of_isCoprime_of_dvd_right hd))
  · rintro rfl
    exact ⟨one_dvd _,isCoprime_one_left⟩

/-- The scalar prefactor times the square-root dual scale. -/
private lemma poisson_sqrt {M E F : ℝ} (hM : 0 < M) (hE : 0 < E) (hF : 0 < F) :
    M/(E*√F) * √(E*F/M) = √M/√E := by
  rw [Real.sqrt_div (mul_nonneg hE.le hF.le),Real.sqrt_mul hE.le]
  have h₁ := Real.sq_sqrt hM.le
  have h₂ := Real.sq_sqrt hE.le
  have h₃ := Real.sqrt_pos.mpr hF
  have h₄ := Real.sqrt_pos.mpr hM
  have h₅ := Real.sqrt_pos.mpr hE
  field_simp
  ring_nf
  simp [h₁,h₂,mul_comm]

/-- The difference of the dual and direct integrals is precisely the bracket
on the left of [(14)](../../../../docs/gl-sieve/report.md#eq-14 "Report, §5"), including its common residue and Euler factors. -/
theorem integralHead_difference {s g f : 𝓘} (hs : Squarefree s) (hg : Squarefree g) (hf : Squarefree f)
    (hgs : IsCoprime g s) (hgf : IsCoprime (s*g) f) (Ψ : 𝓘 →*₀ ℂ)
    (hΨ : ∀ p ∈ (normalizedFactors s).toFinset, Ψ p^2 = 1)
    {M K : ℝ} (hM : 0 < M) (hK : 0 ≤ K) (A : ℂ) :
    let F : ℝ := absNorm f
    (∑ e ∈ idealDivisors (s*g), mu e * Ψ e * (M/(absNorm e*√F) : ℝ) *
      integralHead s 1 f (absNorm e*F/M) K Ψ A) - integralHead s (s*g) f M K Ψ A =
      A*(√M : ℂ)*eulerPhi s*eulerPhi f *
        ((∑ e ∈ idealDivisors g, mu e * halfChar Ψ e) *
          (∑ a ∈ sieveIdeals s K, halfChar Ψ a) -
          eulerPhi g*∑ a ∈ (sieveIdeals s K).filter (IsCoprime · g), halfChar Ψ a) := by
  intro F
  have hF : 0 < F := by dsimp [F]; exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hf.ne_zero)
  have hsg := squarefree_mul_iff.mpr ⟨hgs.symm.isRelPrime,hs,hg⟩
  let good := ∑ a ∈ sieveIdeals s K, halfChar Ψ a
  let bad := ∑ d ∈ idealDivisors s, halfChar Ψ d
  have dual : (∑ e ∈ idealDivisors (s*g), mu e * Ψ e * (M/(absNorm e*√F) : ℝ) *
      integralHead s 1 f (absNorm e*F/M) K Ψ A) =
      (∑ e ∈ idealDivisors (s*g), mu e * halfChar Ψ e) * (A*(√M : ℂ)*eulerPhi f*bad*good) := by
    rw [sum_mul]
    apply sum_congr rfl
    intro e he
    have hE : 0 < (absNorm e : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr
      (ne_zero_of_dvd_ne_zero hsg.ne_zero ((mem_idealDivisors hsg.ne_zero).mp he)))
    rw [integralHead_eq _ _ _ _ _ (by positivity)]
    simp only [one_mul,isCoprime_one_right,filter_true_of_mem (fun _ _ => trivial),halfChar_apply Ψ e,
      invSqrtNorm_apply,Complex.ofReal_inv]
    have hscale := congrArg Complex.ofReal (poisson_sqrt hM hE hF)
    simp only [Complex.ofReal_mul,Complex.ofReal_div] at hscale ⊢
    change _ = _ * (A * _ * eulerPhi f * bad * good)
    linear_combination (mu e * Ψ e * A * eulerPhi f * bad * good) * hscale
  have hfilter : (sieveIdeals s K).filter (IsCoprime · (s*g)) =
      (sieveIdeals s K).filter (IsCoprime · g) := by
    apply filter_congr
    intro a ha
    rw [IsCoprime.mul_right_iff,and_iff_right ((mem_cutoff hK).mp ha).2.2]
  rw [dual,sum_mu_mul_coprime hs hg hgs.symm,integralHead_eq _ _ _ _ _ hM.le,
    directDivisors hs.ne_zero,sum_singleton,map_one,mul_one, eulerPhi_mul hsg hf hgf,
    eulerPhi_mul hs hg hgs.symm,hfilter]
  have hbad := sum_mu_halfChar_mul_sum hs Ψ hΨ
  dsimp only [bad,good]
  linear_combination A*(√M : ℂ)*eulerPhi f*(∑ e ∈ idealDivisors g, mu e * halfChar Ψ e)*
    (∑ a ∈ sieveIdeals s K, halfChar Ψ a) * hbad

end Masullo.QRH.MeanSquare.General
