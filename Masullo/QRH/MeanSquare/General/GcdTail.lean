import Masullo.QRH.MeanSquare.General.TailWindow
import Masullo.QRH.MeanSquare.General.GcdBoundary

/-! # Accumulation of both square truncations and the first dual tail -/

noncomputable section
open Classical NumberField Ideal Finset

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)

theorem card_cutoff_le {I X : ℝ} (count : ∀ y : ℝ, 1 ≤ y → ((idealsLe k y).card : ℝ) ≤ I*y)
    (s : 𝓘) (hX : 1 ≤ X) : ((sieveIdeals s X).card : ℝ) ≤ I*X := by
  apply le_trans (Nat.cast_le.mpr (card_le_card (t := idealsLe k X) ?_)) (count _ hX)
  exact fun a ha => (mem_idealsLe (zero_le_one.trans hX)).mpr (((mem_cutoff (zero_le_one.trans hX)).mp ha).1)

private lemma count_div {I : ℝ} (count : ∀ y : ℝ, 1 ≤ y → ((idealsLe k y).card : ℝ) ≤ I*y)
    {j : 𝓘} (hj : j ≠ 0) : ((idealDivisors j).card : ℝ) ≤ I*absNorm j :=
  (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans (count _ (by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr hj)))

/-- Once both denominators dominate R⁶, the accumulated tail is O(1/R) per pair.
The extra power of R pays for the sum of absolute column coefficients. -/
theorem pairTail_le (s : 𝓘) {C : ℝ} (hC : 0 ≤ C) :
    ∃ A ≥ (0:ℝ), ∀ {R M K Ξ : ℝ} {n : ℕ} {m f : 𝓘} (Ψ : 𝓘 →*₀ ℂ),
      (∀ e, ‖Ψ e‖ ≤ 1) → m ≠ 0 → f ≠ 0 → 1 ≤ R → 1 ≤ M → M ≤ R → 1 ≤ K → K ≤ R →
      (absNorm m : ℝ) ≤ absNorm s*R → (absNorm f : ℝ) ≤ R^2 → R^6 ≤ Ξ^(n+1) →
      (∀ e ∈ idealDivisors m, R^6 ≤ (K/((absNorm e : ℝ)*absNorm f/M))^(n+1)) →
      pairTail s m f M K Ξ C n Ψ ≤ A/R := by
  obtain ⟨I,cnt⟩ := exists_card_idealsLe_le k
  have hI : 0 ≤ I := by simpa using (Nat.cast_nonneg _).trans (cnt 1 le_rfl)
  let S : ℝ := absNorm s
  let D₀ := ((idealDivisors s).card : ℝ)*I*C
  have hD₀ : 0 ≤ D₀ := by dsimp [D₀]; positivity
  have hS : 0 ≤ S := Nat.cast_nonneg _
  let V := D₀*I+C*S
  have hV : 0 ≤ V := by dsimp [V]; positivity
  refine ⟨I*S*V+D₀*(I*S),by positivity,?_⟩
  intro R M K Ξ n m f Ψ hΨ hm hf hR hM hMR hK hKR hms hfs hq hq'
  have hR₀ := zero_lt_one.trans_le hR
  have hden : 0 < R^6 := by positivity
  let F : ℝ := absNorm f
  have hF : 1 ≤ F := by dsimp [F]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr hf)
  let D := ((idealDivisors s).card : ℝ)*(sieveIdeals s K).card*(C/Ξ^(n+1))
  have hD : D ≤ D₀*R/R^6 := by
    calc _ ≤ ((idealDivisors s).card : ℝ)*(I*R)*(C/R^6) := by
               dsimp only [D]
               apply mul_le_mul _ (div_le_div_of_nonneg_left hC hden hq) (div_nonneg hC (hden.trans_le hq).le) (by positivity)
               exact mul_le_mul_of_nonneg_left ((card_cutoff_le cnt s hK).trans (mul_le_mul_of_nonneg_left hKR hI)) (Nat.cast_nonneg _)
         _ = _ := by dsimp [D₀]; ring
  have hc₁ := (count_div cnt hm).trans (mul_le_mul_of_nonneg_left hms hI)
  have hc₂ := (count_div cnt hf).trans (mul_le_mul_of_nonneg_left hfs hI)
  have hc₃ : ((idealDivisors (m*f)).card : ℝ) ≤ I*S*R^3 := by
    apply (count_div cnt (mul_ne_zero hm hf)).trans
    rw [map_mul,Nat.cast_mul]
    calc I*((absNorm m : ℝ)*absNorm f) ≤ I*((S*R)*R^2) := by gcongr
         _ = _ := by ring
  have one e (he : e ∈ idealDivisors m) :
      let X := (absNorm e : ℝ)*F/M
      ‖firstCoeff Ψ M F e‖*(D*(idealDivisors f).card+C*X/(K/X)^(n+1)) ≤ V*R^4/R^6 := by
    intro X
    have he₀ := ne_zero_of_dvd_ne_zero hm ((mem_idealDivisors hm).mp he)
    have hE : 1 ≤ (absNorm e : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr he₀)
    have hE' : (absNorm e : ℝ) ≤ S*R := ((mem_idealsLe (Nat.cast_nonneg _)).mp (mem_filter.mp he).1).trans hms
    have hX : X ≤ S*R^3 := by
      calc X ≤ (absNorm e : ℝ)*F := div_le_self (by positivity [zero_le_one.trans hF]) hM
           _ ≤ (S*R)*R^2 := mul_le_mul hE' hfs (zero_le_one.trans hF) (by positivity)
           _ = _ := by ring
    have hp : ‖firstCoeff Ψ M F e‖ ≤ R := by
      simp only [firstCoeff,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity : 0 ≤ M/((absNorm e : ℝ)*√F))]
      apply (mul_le_of_le_one_left (by positivity) ?_).trans
      · exact (div_le_self (zero_le_one.trans hM) (one_le_mul_of_one_le_of_one_le hE (Real.one_le_sqrt.mpr hF))).trans hMR
      · exact (mul_le_of_le_one_left (norm_nonneg _) (norm_mu_le e)).trans (hΨ e)
    have hd := hq' _ he
    have hX₀ : 0 ≤ X := by dsimp [X,F]; positivity
    calc _ ≤ R*((D₀*R/R^6)*(I*R^2)+C*(S*R^3)/R^6) := by
             apply mul_le_mul hp _ (by positivity [hden.trans_le hd, show 0 ≤ D by dsimp [D]; positivity [hden.trans_le hq]]) hR₀.le
             exact add_le_add (mul_le_mul hD hc₂ (Nat.cast_nonneg _) (by positivity))
               (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hX hC) hden hd)
         _ = _ := by dsimp [V]; ring
  unfold pairTail
  change (∑ e ∈ idealDivisors m, _) + D*(idealDivisors (m*f)).card ≤ _
  calc _ ≤ ((idealDivisors m).card : ℝ)*(V*R^4/R^6)+(D₀*R/R^6)*(I*S*R^3) := by
             apply add_le_add _ (mul_le_mul hD hc₃ (Nat.cast_nonneg _) (by positivity))
             exact (sum_le_sum one).trans_eq (by rw [sum_const,nsmul_eq_mul])
       _ ≤ (I*(S*R))*(V*R^4/R^6)+(D₀*R/R^6)*(I*S*R^3) := by gcongr
       _ = I*S*V/R + (D₀*(I*S)/R)/R := by field_simp
       _ ≤ _ := by rw [add_div]; exact add_le_add le_rfl (div_le_self (by positivity) hR)

end Masullo.QRH.MeanSquare.General
