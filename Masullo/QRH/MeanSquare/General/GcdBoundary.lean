import Masullo.QRH.MeanSquare.General.GcdExpansion

/-! # Boundary regimes of the fixed-gcd estimate -/

noncomputable section
open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum
open scoped SchwartzMap

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)

theorem shell_card_lt_one {s : 𝓘} {P : ℝ} (hP : 0 ≤ P) (hp : P < 1) : (shell s P).card ≤ 1 := by
  apply le_trans (card_le_card (t := {1}) ?_) (by simp)
  intro b hb
  obtain ⟨_,hu,hs,_⟩ := (mem_shell hP).mp hb
  have hlt : absNorm b < 2 := by exact_mod_cast (show (absNorm b : ℝ) < 2 by linarith)
  have hn := absNorm_eq_zero_iff.not.mpr hs.ne_zero
  exact mem_singleton.mpr ((absNorm_eq_one_iff.mp (by omega)).trans Ideal.one_eq_top.symm)

theorem largePart_eq_of_lt_one {s : 𝓘} (hs : Squarefree s) {K : ℝ} (hK : K < 1) (F : 𝓘 → ℂ) :
    largePart hs K F = ∑' a : {a : 𝓘 // a ≠ 0}, F a.val := by
  apply tsum_congr
  intro a
  have hs' := ((squareFactorsEquiv hs).symm a).2.1.prop.1
  have hn : 1 ≤ (absNorm (goodSquarefreePart hs a) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr hs'.ne_zero)
  exact ite_eq_left (hK.trans_le hn)

theorem sum_pairCoefficients_le (s : 𝓘) (P : ℝ) (w : 𝓘 → ℂ) :
    ∑ p ∈ coprimePairs s P, ‖w p.1*star (w p.2)‖ ≤
      (shell s P).card * ∑ b ∈ shell s P, ‖w b‖^2 := by
  simp only [norm_mul,norm_star]
  calc _ ≤ ∑ p ∈ shell s P ×ˢ shell s P, ‖w p.1‖*‖w p.2‖ :=
             sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
       _ = (∑ b ∈ shell s P, ‖w b‖)^2 := by rw [sq,sum_mul_sum,sum_product]
       _ ≤ _ := sq_sum_le_card_mul_sum_sq

variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S

/-- A compactly supported majorant bounds [(9)](../../../../docs/gl-sieve/report.md#eq-9 "Report, §4") at every K. For P < 1 the
shell has at most one element, giving the diagonal estimate O(M). -/
theorem fixedGcd_primalBound {W : 𝓢(ℝ,ℂ)} (hW : IsSieveWeight W) :
    ∃ C ≥ (0:ℝ), ∀ {M : ℝ}, 1 ≤ M → ∀ (N K : ℝ) (g : 𝓘)
      (u : (v : S) → Units.ModPow (v.val.adicCompletion k) 2) (z : 𝓘 → ℂ),
      let P := N/(absNorm g : ℝ)
      let w := reducedCoeff s₀ N (kummerProfile x S) g u z
      ‖fixedGcdSum x B π S W M N K g u z‖ ≤ C*M*(shell s₀ P).card*(∑ b ∈ shell s₀ P, ‖w b‖^2) := by
  obtain ⟨A,hA⟩ := exists_card_idealsLe_le k
  let L := SchwartzMap.seminorm ℝ 0 0 W
  have hL : 0 ≤ L := apply_nonneg ..
  have hA₀ : 0 ≤ A := by simpa using (Nat.cast_nonneg _).trans (hA 1 le_rfl)
  refine ⟨3*A*L,by positivity,?_⟩
  intro M hM N K g u z P w
  have hM₀ := zero_lt_one.trans_le hM
  let m := s₀*g
  let hs := squarefree_badRadical S
  have point (f : 𝓘) :
      ‖largePart hs K (fun a => if IsCoprime a m then kummerIdealCharacter x B π f a * W (absNorm a/M) else 0)‖ ≤
      3*A*L*M := by
    let F (a : 𝓘) := if K < squarefreeSize hs a then kummerIdealCharacter x B π f a else 0
    have he : largePart hs K (fun a => if IsCoprime a m then kummerIdealCharacter x B π f a * W (absNorm a/M) else 0) =
        ∑ a ∈ smoothedRows m M, F a * W (absNorm a/M) := by
      rw [← tsum_smoothedRows m hM₀ hW]
      apply tsum_congr
      intro a
      have hn : a.val ≠ ⊥ := a.prop
      by_cases hc : IsCoprime a.val m <;> by_cases hk : K < (absNorm (goodSquarefreePart hs a) : ℝ) <;>
        simp [F,squarefreeSize,hn,hc,hk]
    rw [he]
    calc _ ≤ ∑ a ∈ smoothedRows m M, ‖F a * W (absNorm a/M)‖ := norm_sum_le _ _
         _ ≤ ∑ _a ∈ smoothedRows m M, L := by
              apply sum_le_sum
              intro a _
              rw [norm_mul]
              apply (mul_le_of_le_one_left (norm_nonneg _) ?_).trans (SchwartzMap.norm_le_seminorm ℝ W _)
              unfold F
              split_ifs <;> try simp
              rcases kummerQuadratic x B π f a with h | h
              · simp [h]
              · rcases sq_eq_one_iff.mp h with h | h <;> simp [h]
         _ ≤ _ := by
              rw [sum_const,nsmul_eq_mul]
              have hc := (Nat.cast_le.mpr (card_le_card (s := smoothedRows m M)
                ((filter_subset _ _).trans (erase_subset ..)))).trans (hA (3*M) (by linarith))
              nlinarith [mul_le_mul_of_nonneg_right hc hL]
  calc _ ≤ ∑ p ∈ coprimePairs s₀ P, ‖w p.1*star (w p.2)‖*(3*A*L*M) :=
             (norm_sum_le _ _).trans (sum_le_sum fun p _ => by rw [norm_mul]; gcongr; exact point _)
       _ ≤ _ := by
             rw [← sum_mul]
             simpa only [mul_assoc,mul_comm,mul_left_comm] using
               mul_le_mul_of_nonneg_right (sum_pairCoefficients_le s₀ P w) (show 0 ≤ 3*A*L*M by positivity)

/-- Below the unit cutoff the full first summation applies directly to the
original coefficients on the fixed gcd fibre. -/
theorem fixedGcd_smallCutoff {W H : ℝ → ℂ} (fe : QuadraticHeckeSummation k W H)
    (ht : KummerTameConductor S x B.local) (ray : KummerRayRealisation x B π S) :
    ∃ A ≥ (0:ℝ), ∀ {M N K : ℝ}, 0 < M → 0 ≤ N → K < 1 → ∀ {g : 𝓘}, g ∈ shellDivisors s₀ N →
      let P := N/(absNorm g : ℝ)
      1 ≤ P → ∀ (u : (v : S) → Units.ModPow (v.val.adicCompletion k) 2) (z : 𝓘 → ℂ),
      let w := reducedCoeff s₀ N (kummerProfile x S) g u z
      ‖fixedGcdSum x B π S W M N K g u z‖ ≤ A*(idealDivisors (s₀*g)).card*P^2*(∑ b ∈ shell s₀ P, ‖w b‖^2) := by
  obtain ⟨A,hA,h⟩ := kummerUnrestrictedPairBound x B π S fe ht ray
  refine ⟨A,hA,?_⟩
  intro M N K hM hN hK g hgs P hP u z w
  obtain ⟨hg,hgood,-⟩ := shellDivisor_good hN hgs
  unfold fixedGcdSum
  simp_rw [largePart_eq_of_lt_one _ hK]
  apply h hP hM (squarefree_mul_iff.mpr ⟨hgood.symm.isRelPrime,squarefree_badRadical S,hg⟩)
  intro p hp hb hc
  obtain ⟨hb',hc'⟩ := mem_product.mp (mem_filter.mp hp).1
  apply reduced_profile x S hN hg.ne_zero _ _ hb hc
  · exact ((mem_shell (zero_le_one.trans hP)).mp hb').2.2.1.ne_zero
  · exact ((mem_shell (zero_le_one.trans hP)).mp hc').2.2.1.ne_zero

end Masullo.QRH.MeanSquare.General
