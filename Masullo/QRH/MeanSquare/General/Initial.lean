import Masullo.QRH.MeanSquare.General.InitialKernel
import Masullo.QRH.MeanSquare.General.Gram

/-! # The initial exponent two over an arbitrary number field -/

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

/-- The base of the exponent iteration. Splitting into local profiles ensures
that every distinct pair uses [(7)](../../../../docs/gl-sieve/report.md#eq-7 "Report, §4") at exactly the reduced conductor. -/
theorem kummerInitialExponent {W : 𝓢(ℝ,ℂ)} (hW : IsSieveWeight W) {H : ℝ → ℂ}
    (fe : QuadraticHeckeSummation k W H) (ht : KummerTameConductor S x B.local)
    (ray : KummerRayRealisation x B π S) : ShellExponent s₀ β 2 := by
  classical
  intro η hη
  obtain ⟨T,hT,hoff⟩ := kummerOffDiagonal x B π S hW fe ht ray hη
  obtain ⟨A₀,hA₀⟩ := exists_card_idealsLe_le k
  let A := max 0 A₀
  have hA : 0 ≤ A := le_max_left _ _
  let L := (SchwartzMap.seminorm ℝ 0 0) W
  have hL : 0 ≤ L := apply_nonneg _ _
  let V := (v : S) → Units.ModPow (v.val.adicCompletion k) 2
  let : Finite V := finiteAdicProfiles S
  let : Fintype V := Fintype.ofFinite V
  let cl (b : 𝓘) : V := fun v => kummerClass x b v.val
  let C := 3*A*L+2*A*T
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨(univ : Finset V).card*C,by positivity,?_⟩
  intro M N hM hN
  have hM₀ := zero_lt_one.trans_le hM
  have hN₀ := zero_lt_one.trans_le hN
  let R := smoothedRows s₀ M
  let t (a : 𝓘) := (W (absNorm a/M)).re
  have he (a : 𝓘) : (t a : ℂ) = W (absNorm a/M) := Complex.ext rfl (by simp [hW.1])
  have count (Z : ℝ) (hZ : 1 ≤ Z) : ((idealsLe k Z).card : ℝ) ≤ A*Z :=
    (hA₀ _ hZ).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hZ))
  have hrows : (R.card : ℝ) ≤ A*(3*M) :=
    (Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans (erase_subset _ _)))).trans
      (count _ (by linarith))
  have hcols : ((shell s₀ N).card : ℝ) ≤ A*(2*N) :=
    (Nat.cast_le.mpr (card_le_card ((filter_subset _ _).trans (filter_subset _ _)))).trans
      (count _ (by linarith))
  have hnorm := (goodIdealCharacter_entries x B π s₀).norm_le
  have hdiag (b : 𝓘) :
      ‖∑ a ∈ R, (t a : ℂ)*(β a b * star (β a b))‖ ≤ 3*A*L*M := by
    calc _ ≤ ∑ a ∈ R, ‖(t a : ℂ)*(β a b * star (β a b))‖ := norm_sum_le _ _
         _ ≤ ∑ _a ∈ R, L := by
           apply sum_le_sum
           intro a _
           rw [he,norm_mul,norm_mul,norm_star]
           calc _ ≤ L*(1*1) := mul_le_mul (SchwartzMap.norm_le_seminorm ℝ W _)
                  (mul_le_mul (hnorm _ _) (hnorm _ _) (norm_nonneg _) zero_le_one) (by positivity) hL
                _ = _ := by ring
         _ ≤ _ := by rw [sum_const,nsmul_eq_mul]; nlinarith [mul_le_mul_of_nonneg_right hrows hL]
  have hNη : N^η ≤ (M*N)^η := Real.rpow_le_rpow hN₀.le
    (le_mul_of_one_le_left hN₀.le hM) hη.le
  have hMNη := Real.one_le_rpow (one_le_mul_of_one_le_of_one_le hM hN) hη.le
  have hclass (u : V) : SieveBound (shell s₀ M) ((shell s₀ N).filter (cl · = u)) β
      (C*(M*N)^η*(M+N^(2:ℝ))) := by
    refine (sieveBound_of_gram (shell_subset_smoothedRows s₀ hM₀.le) _ t β
      (D := 3*A*L*M) (T := T*N^η*N) (by positivity) (fun a _ => hW.2.1 _) ?_
      (fun b _ => hdiag b) ?_).mono ?_
    · intro a ha
      obtain ⟨h₁,h₂,-⟩ := (mem_shell hM₀.le).mp ha
      exact hW.2.2.1 _ ((le_div_iff₀ hM₀).mpr (by linarith)) ((div_le_iff₀ hM₀).mpr h₂)
    · intro b hb c hc hne
      simp only [he]
      obtain ⟨hb,eb⟩ := mem_filter.mp hb
      obtain ⟨hc,ec⟩ := mem_filter.mp hc
      exact hoff M N hM₀ hN b hb c hc hne fun v hv => congrFun (eb.trans ec.symm) ⟨v,hv⟩
    · have hcc := (Nat.cast_le.mpr (card_le_card (filter_subset (cl · = u) (shell s₀ N)))).trans hcols
      rw [Real.rpow_two]
      calc _ ≤ 3*A*L*M + (A*(2*N))*(T*N^η*N) := by gcongr
           _ = 3*A*L*(1*M) + 2*A*T*(N^η*N^2) := by ring
           _ ≤ 3*A*L*((M*N)^η*M) + 2*A*T*((M*N)^η*N^2) := by gcongr
           _ ≤ C*(M*N)^η*(M+N^2) := by
             dsimp [C]
             nlinarith [mul_nonneg (show 0 ≤ 3*A*L*(M*N)^η by positivity) (sq_nonneg N),
               mul_nonneg (show 0 ≤ 2*A*T*(M*N)^η by positivity) hM₀.le]
  exact (SieveBound.of_col_fibres univ cl (fun _ _ => mem_univ _) (fun u _ => hclass u)).mono
    (le_of_eq (by ring))

end Masullo.QRH.MeanSquare.General
