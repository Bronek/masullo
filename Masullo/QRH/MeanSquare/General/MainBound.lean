import Masullo.QRH.MeanSquare.General.MainTerm
import Masullo.QRH.MeanSquare.General.WeightedError

/-! # Estimate for the surviving rows of the fixed-gcd half-moment -/

noncomputable section

open Classical NumberField Ideal Finset

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
variable {s : Ideal (𝓞 k)} {H : Ideal (𝓞 k) → Ideal (𝓞 k) → ℂ}

/-- Coprimality costs one divisor count in the main term. The bounded row weight
can be extracted after the signed column sum is formed. -/
theorem mainPairBound {P K L : ℝ} (hP : 0 ≤ P) (hL : 0 ≤ L)
    (bound : SieveBound (sieveIdeals s K) (sieveIdeals s (2*P)) H L)
    (rows : Finset 𝓘) (hr : rows ⊆ sieveIdeals s K) (v v' w : 𝓘 → ℂ)
    (hv : ∀ b ∈ shell s P, ‖v b‖ ≤ ‖w b‖) (hv' : ∀ b ∈ shell s P, ‖v' b‖ ≤ ‖w b‖) :
    ∑ a ∈ rows, ‖∑ p ∈ coprimePairs s P, (v p.1 * H a p.1) * (v' p.2 * H a p.2)‖ ≤
      L * ∑ b ∈ shell s P, (idealDivisors b).card * ‖w b‖^2 := by
  let S := shell s P
  let T := idealsLe k (2*P)
  have hsq b (hb : b ∈ S) := ((mem_shell hP).mp hb).2.2.1
  have hdiv b (hb : b ∈ S) r (hd : r ∣ b) : r ∈ T := by
    apply (mem_idealsLe (by positivity)).mpr
    apply le_trans _ ((mem_shell hP).mp hb).2.1
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr (hsq b hb).ne_zero)) (map_dvd absNorm hd)
  have eq (a : 𝓘) := sum_coprime_dvd_dvd_eq S T hsq hdiv 1 1 (fun b => v b * H a b) (fun b => v' b * H a b)
  simp only [one_dvd, and_true, true_and] at eq
  have moment (z : 𝓘 → ℂ) (hz : ∀ b ∈ S, ‖z b‖ ≤ ‖w b‖) (r : 𝓘) :
      ∑ a ∈ rows, ‖∑ b ∈ S.filter (r ∣ ·), z b * H a b‖^2 ≤
      L * ∑ b ∈ S.filter (r ∣ ·), ‖w b‖^2 := by
    refine ((bound.restrict hr ((filter_subset _ _).trans (filter_subset _ _))) z).trans ?_
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun b hb => pow_le_pow_left₀ (norm_nonneg _) (hz b (mem_filter.mp hb).1) _) hL
  have hrow (a : 𝓘) : ‖∑ p ∈ coprimePairs s P, (v p.1 * H a p.1) * (v' p.2 * H a p.2)‖ ≤
      ∑ r ∈ T, (‖∑ b ∈ S.filter (r ∣ ·), v b * H a b‖^2 + ‖∑ b ∈ S.filter (r ∣ ·), v' b * H a b‖^2)/2 := by
    rw [show coprimePairs s P = (S ×ˢ S).filter (fun p => IsCoprime p.1 p.2) from rfl, eq]
    refine (norm_sum_le _ _).trans (sum_le_sum fun r _ => ?_)
    rw [norm_mul, norm_mul]
    refine (mul_le_of_le_one_left (by positivity) (norm_mu_le r)).trans ?_
    nlinarith [sq_nonneg (‖∑ b ∈ S.filter (r ∣ ·), v b * H a b‖ - ‖∑ b ∈ S.filter (r ∣ ·), v' b * H a b‖)]
  refine (sum_le_sum fun a (_ : a ∈ rows) => hrow a).trans ?_
  rw [sum_comm]
  calc _ ≤ ∑ r ∈ T, L * ∑ b ∈ S.filter (r ∣ ·), ‖w b‖^2 := by
         refine sum_le_sum fun r _ => ?_
         rw [← sum_div, sum_add_distrib]
         linarith [moment v hv r, moment v' hv' r]
       _ = _ := by
         rw [← mul_sum]
         congr 1
         simp_rw [sum_filter, sum_comm (s := T)]
         apply sum_congr rfl
         intro b hb
         rw [← sum_filter, sum_const, nsmul_eq_mul]
         have e : T.filter (· ∣ b) = idealDivisors b := by
           ext r
           rw [mem_filter, mem_idealDivisors (hsq b hb).ne_zero]
           exact ⟨And.right, fun h => ⟨hdiv b hb r h,h⟩⟩
         rw [e]

/-- Bound after [(14)](../../../../docs/gl-sieve/report.md#eq-14 "Report, §5") with both divisors of `g` still visible. The column factors `θ`
may include `Φ(b)` and the uniformiser signs in [(2)](../../../../docs/gl-sieve/report.md#eq-2 "Report, §2"). -/
theorem mainRemainder_le {P K M L T : ℝ} (hP : 0 ≤ P) (hK : 0 < K) (hM : 0 ≤ M)
    (hL : 0 ≤ L) (g : 𝓘) (hg : g ≠ 0)
    (bound : SieveBound (sieveIdeals s K) (sieveIdeals s (2*P)) H L)
    (hT : ∀ b ∈ shell s P, ((idealDivisors b).card : ℝ) ≤ T)
    (θ : 𝓘 → 𝓘 → ℂ) (hθ : ∀ y b, ‖θ y b‖ ≤ 1) (w : 𝓘 → ℂ) :
    ‖∑ d ∈ idealDivisors g, ∑ e ∈ idealDivisors g, ∑ h ∈ (sieveIdeals s K).filter
        (fun h => IsCoprime h g ∧ K < (absNorm (h*d) : ℝ)),
        mu e * ((√M/√(absNorm (h*d*e) : ℝ) : ℝ) : ℂ) *
        ∑ p ∈ coprimePairs s P,
          ((w p.1 * θ (d*e) p.1) * H h p.1) * ((star (w p.2) * θ (d*e) p.2) * H h p.2)‖ ≤
    ((idealDivisors g).card : ℝ)^2 * (√(M/K) * L * T * ∑ b ∈ shell s P, ‖w b‖^2) := by
  have hD (d : 𝓘) (e : 𝓘) (he : e ∈ idealDivisors g) :
      let rows := (sieveIdeals s K).filter (fun h => IsCoprime h g ∧ K < (absNorm (h*d) : ℝ))
      let pair (h : 𝓘) := ∑ p ∈ coprimePairs s P,
        ((w p.1 * θ (d*e) p.1) * H h p.1) * ((star (w p.2) * θ (d*e) p.2) * H h p.2)
      ‖∑ h ∈ rows, mu e * ((√M/√(absNorm (h*d*e) : ℝ) : ℝ) : ℂ) * pair h‖ ≤
        √(M/K) * L * T * ∑ b ∈ shell s P, ‖w b‖^2 := by
    intro rows pair
    have he0 := ne_zero_of_dvd_ne_zero hg ((mem_idealDivisors hg).mp he)
    have he₁ : 1 ≤ (absNorm e : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr he0)
    have hp := mainPairBound hP hL bound rows (filter_subset _ _)
      (fun b => w b * θ (d*e) b) (fun b => star (w b) * θ (d*e) b) w
      (fun b _ => (norm_mul _ _).le.trans (mul_le_of_le_one_right (norm_nonneg _) (hθ (d*e) b)))
      (fun b _ => by rw [norm_mul, norm_star]; exact mul_le_of_le_one_right (norm_nonneg _) (hθ (d*e) b))
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ h ∈ rows, √(M/K) * ‖pair h‖ := by
           refine sum_le_sum fun h hh => ?_
           rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
           apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
           apply (mul_le_of_le_one_left (by positivity) (norm_mu_le e)).trans
           rw [Real.sqrt_div hM]
           apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hK)
           apply Real.sqrt_le_sqrt
           rw [map_mul, Nat.cast_mul]
           exact (mem_filter.mp hh).2.2.le.trans (le_mul_of_one_le_right (Nat.cast_nonneg _) he₁)
         _ ≤ √(M/K) * (L * ∑ b ∈ shell s P, (idealDivisors b).card * ‖w b‖^2) := by
           rw [← mul_sum]
           exact mul_le_mul_of_nonneg_left hp (Real.sqrt_nonneg _)
         _ ≤ √(M/K) * (L * (T * ∑ b ∈ shell s P, ‖w b‖^2)) := by
           rw [Finset.mul_sum (shell s P) (fun b => ‖w b‖^2) T]
           gcongr with b hb
           exact hT b hb
         _ = _ := by ring
  calc _ ≤ ∑ d ∈ idealDivisors g, ∑ e ∈ idealDivisors g, √(M/K) * L * T * ∑ b ∈ shell s P, ‖w b‖^2 :=
         (norm_sum_le _ _).trans (sum_le_sum fun d _ => (norm_sum_le _ _).trans (sum_le_sum (hD d)))
       _ = _ := by simp [sq, mul_assoc]

end Masullo.QRH.MeanSquare.General
