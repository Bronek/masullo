import Masullo.QRH.MeanSquare.General.LargeGcd
import Masullo.QRH.MeanSquare.General.FromProposition

/-! # Proposition 5.2 for the Kummer comparison over a number field -/

noncomputable section
open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum
open scoped SchwartzMap

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S
local notation "β" => fun a b => goodIdealCharacter x B π b a

/-- The fixed-gcd replacement [(15)](../../../../docs/gl-sieve/report.md#eq-15 "Report, §5") for GL Proposition 5.2, throughout [(10)](../../../../docs/gl-sieve/report.md#eq-10 "Report, §4"),
including bounded R and P or K below the unit cutoff. -/
theorem kummerPropositionFiveTwo {W : 𝓢(ℝ,ℂ)} (hW : IsSieveWeight W) {H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (fe : QuadraticHeckeSummation k W H) (summ : SquareWeightSummation k W H J)
    (ht : KummerTameConductor S x B.local) (ray : KummerRayRealisation x B π S) (recip : KummerReciprocity x B π S)
    {α : ℝ} (hα : 1 ≤ α) (hE : ShellExponent s₀ β α) : PropositionFiveTwo x B π S α W := by
  intro ν ρ hν hρ
  obtain ⟨R₀,C₀,hC₀,large⟩ := fixedGcd_large x B π S fe summ ht ray recip hα hE hν hρ
  obtain ⟨C₁,hC₁,primal⟩ := fixedGcd_primalBound x B π S hW
  obtain ⟨C₂,hC₂,small⟩ := fixedGcd_smallCutoff x B π S fe ht ray
  obtain ⟨A,hA,divs⟩ := card_idealDivisors_le (k := k) hρ
  obtain ⟨I,cnt⟩ := exists_card_idealsLe_le k
  have hI : 0 ≤ I := by simpa using (Nat.cast_nonneg _).trans (cnt 1 le_rfl)
  let L := max 1 (I*R₀)
  let D := C₂*A*(absNorm s₀ : ℝ)^ρ
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hL := le_max_left (1:ℝ) (I*R₀)
  let C := C₀+C₁*L+D
  have hC : 0 ≤ C := by dsimp [C]; positivity [zero_le_one.trans hL]
  refine ⟨C,hC,?_⟩
  intro M N K hM hN hK low high g hgs u z P w
  let R := 2*M*N
  let Z := M+P+√M*K^(α-1/2)+P*√(M/K)
  let E := ∑ b ∈ shell s₀ P, ‖w b‖^2
  have hM₀ := zero_lt_one.trans_le hM
  have hN₀ := zero_lt_one.trans_le hN
  have hMN := one_le_mul_of_one_le_of_one_le hM hN
  have hR : 1 ≤ R := by dsimp [R]; linarith
  have hNR : 2*N ≤ R := by dsimp [R]; nlinarith [le_mul_of_one_le_left hN₀.le hM]
  have hg := shellDivisor_good hN₀.le hgs
  have hG : 1 ≤ (absNorm g : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr hg.1.ne_zero)
  have hP : 0 < P := div_pos hN₀ (zero_lt_one.trans_le hG)
  have hPN : P ≤ N := div_le_self hN₀.le hG
  have hPR : 2*P ≤ R := (mul_le_mul_of_nonneg_left hPN (by norm_num)).trans hNR
  have hZ : M ≤ Z := by dsimp [Z]; nlinarith [show 0 ≤ √M*K^(α-1/2) by positivity,show 0 ≤ P*√(M/K) by positivity]
  have hE₀ : 0 ≤ E := sum_nonneg fun _ _ => sq_nonneg _
  have hRρ := Real.one_le_rpow hR hρ.le
  have crude (hc : ((shell s₀ P).card : ℝ) ≤ L) :
      ‖fixedGcdSum x B π S W M N K g u z‖ ≤ C*R^ρ*Z*E := by
    apply (primal hM N K g u z).trans
    calc C₁*M*(shell s₀ P).card*E ≤ C₁*M*L*E := by gcongr
         _ = (C₁*L)*M*E := by ring
         _ ≤ C*R^ρ*Z*E := by
           apply mul_le_mul_of_nonneg_right _ hE₀
           exact mul_le_mul ((show C₁*L ≤ C by dsimp [C]; linarith).trans (le_mul_of_one_le_right hC hRρ))
             hZ hM₀.le (mul_nonneg hC (zero_le_one.trans hRρ))
  by_cases hp : 1 ≤ P
  · by_cases hk : 1 ≤ K
    · by_cases hr : R₀ ≤ R
      · apply (large hM hN hk hr low high hgs hp u z).trans
        change C₀*R^ρ*Z*E ≤ C*R^ρ*Z*E
        gcongr; dsimp [C]; nlinarith [mul_nonneg hC₁ (zero_le_one.trans hL)]
      · apply crude
        have cols : ((shell s₀ P).card : ℝ) ≤ I*(2*P) := (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
          (card_cutoff_le cnt s₀ (by linarith))
        exact cols.trans ((mul_le_mul_of_nonneg_left (hPR.trans (le_of_not_ge hr)) hI).trans (le_max_right ..))
    · apply (small hM₀ hN₀.le (lt_of_not_ge hk) hgs hp u z).trans
      have hτ : ((idealDivisors (s₀*g)).card : ℝ) ≤ A*((absNorm s₀ : ℝ)^ρ*R^ρ) := by
        apply (divs _ (mul_ne_zero (squarefree_badRadical S).ne_zero hg.1.ne_zero)).trans
        rw [map_mul,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
        gcongr; exact hg.2.2.trans hNR
      have hPsq : P^2 ≤ M := by
        have hq := (le_mul_of_one_le_right (div_nonneg (sq_nonneg N) hM₀.le) (Real.one_le_rpow hMN hν.le)).trans low
        have hNsq := (div_le_iff₀ hM₀).mp (hq.trans (le_of_not_ge hk))
        exact (pow_le_pow_left₀ hP.le hPN 2).trans (by linarith)
      change C₂*(idealDivisors (s₀*g)).card*P^2*E ≤ C*R^ρ*Z*E
      calc _ ≤ C₂*(A*((absNorm s₀ : ℝ)^ρ*R^ρ))*Z*E := by gcongr; exact hPsq.trans hZ
           _ = D*R^ρ*Z*E := by dsimp [D]; ring
           _ ≤ _ := by gcongr; dsimp [C]; nlinarith [mul_nonneg hC₁ (zero_le_one.trans hL)]
  · exact crude ((Nat.cast_le_one.mpr (shell_card_lt_one hP.le (lt_of_not_ge hp))).trans hL)

end Masullo.QRH.MeanSquare.General
