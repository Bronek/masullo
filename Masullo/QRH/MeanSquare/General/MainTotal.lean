import Masullo.QRH.MeanSquare.General.GcdMain

/-! # Substitution of the transposed cutoff in the signed main term -/

noncomputable section
open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S
local notation "β" => fun a b => goodIdealCharacter x B π b a

theorem kummerMain_le (ht : KummerTameConductor S x B.local) (recip : KummerReciprocity x B π S)
    {α η : ℝ} (hα : 1 ≤ α) (hE : ShellExponent s₀ β α) (hη : 0 < η) (A : ℂ) :
    ∃ C ≥ (0:ℝ), ∀ {M P K R : ℝ}, 0 < M → 1 ≤ P → 1 ≤ K → K ≤ R → 2*P ≤ R →
      ∀ {g : 𝓘}, Squarefree g → IsCoprime g s₀ → (absNorm g : ℝ) ≤ R →
      ∀ (w : 𝓘 → ℂ), (∀ b ∈ shell s₀ P, w b ≠ 0 → IsCoprime g b) →
      (∀ b ∈ shell s₀ P, ∀ c ∈ shell s₀ P, w b ≠ 0 → w c ≠ 0 → ∀ v ∈ S, kummerClass x b v = kummerClass x c v) →
      ‖∑ p ∈ coprimePairs s₀ P, w p.1*star (w p.2)*pairIntegral s₀ g (p.1*p.2) M K
        (kummerIdealCharacter x B π (p.1*p.2)) A‖ ≤
        C*(R^η)^5*(P*√(M/K)+√M*K^(α-1/2))*(∑ b ∈ shell s₀ P, ‖w b‖^2) := by
  obtain ⟨T,hT,τ⟩ := card_idealDivisors_le (k := k) hη
  obtain ⟨Ct,hCt,transp⟩ := kummerTransposedCutoff x B π S recip hα hη hE
  let C := 2*‖A*eulerPhi s₀‖*T^3*Ct
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro M P K R hM hP hK hKR hPR g hg hgs hgR w support profile
  let F := R^η
  have hR := hK.trans hKR
  have hF : 0 ≤ F := Real.rpow_nonneg (zero_le_one.trans hR) _
  have h₂P : 1 ≤ 2*P := by linarith
  have hK₀ := zero_lt_one.trans_le hK
  have τb b (hb : b ∈ shell s₀ P) : ((idealDivisors b).card : ℝ) ≤ T*F := by
    obtain ⟨-,hu,bs,-⟩ := (mem_shell (zero_le_one.trans hP)).mp hb
    exact (τ _ bs.ne_zero).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) (hu.trans hPR) hη.le) hT)
  have τg := (τ _ hg.ne_zero).trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hgR hη.le) hT)
  have prod : (K*(2*P))^η ≤ F^2 := by
    rw [Real.mul_rpow hK₀.le (by positivity),sq]; dsimp [F]; gcongr
  have scal : √(M/K)*(2*P+K^α) ≤ 2*(P*√(M/K)+√M*K^(α-1/2)) := by
    have he : √(M/K)*K^α = √M*K^(α-1/2) := by
      rw [Real.sqrt_div hM.le,Real.sqrt_eq_rpow K,Real.rpow_sub hK₀]; ring
    rw [mul_add,he]
    nlinarith [show 0 ≤ √M*K^(α-1/2) by positivity]
  let energy := ∑ b ∈ shell s₀ P, ‖w b‖^2
  have henergy : 0 ≤ energy := sum_nonneg fun _ _ => sq_nonneg _
  have bound := sum_pairIntegral_le x B π S ht hg hgs (zero_le_one.trans hP) hM hK₀
    (show 0 ≤ Ct*(K*(2*P))^η*(2*P+K^α) by positivity) (transp K _ hK h₂P) τb w support profile A
  apply bound.trans
  calc _ = ‖A*eulerPhi s₀‖*((idealDivisors g).card : ℝ)^2*Ct*((K*(2*P))^η)*
              (√(M/K)*(2*P+K^α))*(T*F)*energy := by dsimp [energy]; ring
       _ ≤ ‖A*eulerPhi s₀‖*(T*F)^2*Ct*F^2*(2*(P*√(M/K)+√M*K^(α-1/2)))*(T*F)*energy := by
             gcongr
       _ = _ := by dsimp [C,F,energy]; ring

end Masullo.QRH.MeanSquare.General
