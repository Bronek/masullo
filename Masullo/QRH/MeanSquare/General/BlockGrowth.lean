import Masullo.QRH.MeanSquare.General.RowBlocks

/-! # Uniform growth estimates for the multiplicities in [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4") -/

noncomputable section
open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum UniqueFactorizationMonoid

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)

theorem logPower_le (r : ℕ) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ (0:ℝ), ∀ R : ℝ, 1 ≤ R → (1+Real.log R)^r ≤ C*R^η := by
  let t := η/(r+1)
  have ht : 0 < t := by dsimp [t]; positivity
  refine ⟨(1+1/t)^r,by positivity,?_⟩
  intro R hR
  have hp := Real.one_le_rpow hR ht.le
  have hl := Real.log_le_rpow_div (zero_le_one.trans hR) ht
  have h : 1+Real.log R ≤ (1+1/t)*R^t := by rw [add_mul]; linarith [show 1/t*R^t = R^t/t by ring]
  calc _ ≤ ((1+1/t)*R^t)^r := pow_le_pow_left₀ (by linarith [Real.log_nonneg hR]) h _
       _ = (1+1/t)^r*R^(t*(r:ℝ)) := by rw [mul_pow,Real.rpow_mul (zero_le_one.trans hR),Real.rpow_natCast]
       _ ≤ _ := by
         gcongr
         have he : t*((r:ℝ)+1) = η := div_mul_cancel₀ _ (by positivity)
         linarith

theorem secondaryCount_le (s : 𝓘) (hs : s ≠ 0) :
    ∃ C ≥ (1:ℝ), ∀ Ξ : ℝ, 1 ≤ Ξ →
      ((ErrorBlock.secondaryIndices k (secondaryCutoff s Ξ)).card : ℝ) ≤ C*Ξ^2 := by
  obtain ⟨A,hA⟩ := exists_card_idealsLe_le k
  let l := ErrorBlock.FixedGcdData.lambda (s := s)
  have hn : 1 ≤ (absNorm s : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr hs)
  have hl : 0 < l := by dsimp [l,ErrorBlock.FixedGcdData.lambda]; positivity
  have hl' : l ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
  let A' := max 1 A
  refine ⟨A'*(4/l^2+1),one_le_mul_of_one_le_of_one_le (le_max_left ..) (by linarith [show 0 ≤ 4/l^2 by positivity]),?_⟩
  intro Ξ hΞ
  have harg : 1 ≤ 4*Ξ^2/l^2 := (le_div_iff₀ (by positivity)).mpr (by nlinarith [pow_le_one₀ hl.le hl' (n := 2),one_le_pow₀ hΞ (n := 2)])
  have hlo : 1 ≤ secondaryCutoff s Ξ := harg.trans (Nat.le_ceil _)
  have hhi : secondaryCutoff s Ξ ≤ (4/l^2+1)*Ξ^2 := by
    calc _ ≤ 4*Ξ^2/l^2+1 := (Nat.ceil_lt_add_one (by positivity)).le
         _ ≤ _ := by rw [add_mul]; linarith [one_le_pow₀ hΞ (n := 2),show 4/l^2*Ξ^2=4*Ξ^2/l^2 by ring]
  calc _ ≤ ((idealsLe k (secondaryCutoff s Ξ)).card : ℝ) := by exact_mod_cast card_le_card (erase_subset ..)
       _ ≤ A * secondaryCutoff s Ξ := hA _ hlo
       _ ≤ A' * ((4/l^2+1)*Ξ^2) := mul_le_mul (le_max_right ..) hhi (zero_le_one.trans hlo) (zero_le_one.trans (le_max_left ..))
       _ = _ := by ring

/-- The geometric factor in the block bound has uniform row-scale dependence
`√M K^(α−1/2)`. -/
theorem blockScale_le {P M K A R C Ξ η α l : ℝ} (hP : 0 ≤ P) (hM : 0 ≤ M)
    (hA : 0 < A) (hAK : A ≤ K) (hAR : A ≤ R) (hPR : P ≤ R) (hC : 0 ≤ C)
    (hΞ : 0 ≤ Ξ) (hη : 0 ≤ η) (hα : 1 ≤ α) (hl : 0 < l) (dual : Bool) :
    let V := 4*Ξ/l
    C*(4*A*P)^η*(3*(V*(if dual then M else P))+2*(V*√(M/A)*(2*A)^α)) ≤
      (C*4^η*(4/l)*(3+2*2^α))*((R^η)^2*Ξ)*(M+P+√M*K^(α-1/2)) := by
  intro V
  have hR := hA.trans_le hAR
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hp : (4*A*P)^η ≤ 4^η*(R^η)^2 := by
    rw [Real.mul_rpow (by positivity) hP,Real.mul_rpow (by norm_num) hA.le,sq,mul_assoc]
    gcongr
  have hz : √(M/A)*(2*A)^α ≤ 2^α*(√M*K^(α-1/2)) := by
    rw [Real.sqrt_div hM,Real.sqrt_eq_rpow A, Real.mul_rpow (by norm_num) hA.le]
    calc _ = 2^α*(√M*(A^α/A^(1/2:ℝ))) := by ring
         _ ≤ _ := by rw [← Real.rpow_sub hA]; gcongr; linarith
  have hs : (if dual then M else P) ≤ M+P := by split_ifs <;> linarith
  let T := M+P+√M*K^(α-1/2)
  have hT : 0 ≤ √M*K^(α-1/2) := by positivity [hA.trans_le hAK]
  have h₁ : (if dual then M else P) ≤ T := hs.trans (le_add_of_nonneg_right hT)
  have h₂ : √(M/A)*(2*A)^α ≤ 2^α*T :=
    hz.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (add_nonneg hM hP)) (by positivity))
  calc _ ≤ C*(4^η*(R^η)^2)*(3*(V*T)+2*(V*(2^α*T))) := by
             rw [mul_assoc V]
             gcongr
       _ = _ := by dsimp [V,T]; ring

end Masullo.QRH.MeanSquare.General
