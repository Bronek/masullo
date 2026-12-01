import Masullo.QRH.MeanSquare.General.KummerSummation
import Masullo.QRH.MeanSquare.General.SquareSlices

/-! # The direct and dual heads of the reduced-pair kernel in [(9)](../../../../docs/gl-sieve/report.md#eq-9 "Report, §4") -/

noncomputable section

open Classical NumberField Ideal IsDedekindDomain HeightOneSpectrum Finset

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
local notation "NZ" => {v : 𝓘 // v ≠ 0}

/-- The finite head before the second summation. -/
def squareHead (W H : ℝ → ℂ) (i : Bool) (Ψ : 𝓘 →*₀ ℂ) (f m s : 𝓘) (X K : ℝ) : ℂ :=
  ∑ d ∈ idealDivisors s, ∑ a ∈ sieveIdeals s K, squareSlice W H i Ψ f m X d a

/-- The contribution above the cutoff in the good squarefree part. -/
def largePart {s : 𝓘} (hs : Squarefree s) (K : ℝ) (F : 𝓘 → ℂ) : ℂ :=
  ∑' j : NZ, if K < (absNorm (goodSquarefreePart hs j) : ℝ) then F j.val else 0

private lemma sum_head_add_large {s : 𝓘} (hs : Squarefree s) {K : ℝ} (hK : 0 ≤ K)
    (F : 𝓘 → ℂ) (hF : Summable fun j : NZ => F j.val) :
    (∑' j : NZ, F j.val) = (∑' j : NZ, if goodSquarefreePart hs j ∈ sieveIdeals s K then
      F j.val else 0) + largePart hs K F := by
  have hmem (j : NZ) : goodSquarefreePart hs j ∈ sieveIdeals s K ↔
      (absNorm (goodSquarefreePart hs j) : ℝ) ≤ K := by
    rw [mem_cutoff hK]
    exact and_iff_left (((squareFactorsEquiv hs).symm j).2.1.prop)
  let P (j : NZ) := (absNorm (goodSquarefreePart hs j) : ℝ) ≤ K
  have hi (p : NZ → Prop) [DecidablePred p] :
      Summable fun j : NZ => if p j then F j.val else 0 :=
    Summable.of_norm_bounded hF.norm fun j => by split_ifs <;> simp
  simp_rw [hmem]
  unfold largePart
  rw [← (hi P).tsum_add (hi (fun j => K < (absNorm (goodSquarefreePart hs j) : ℝ)))]
  apply tsum_congr
  intro j
  rcases le_or_gt (absNorm (goodSquarefreePart hs j) : ℝ) K with h | h <;> simp [P,h,not_lt_of_ge,not_le_of_gt]

private lemma head_add_large {s f : 𝓘} (hs : Squarefree s) (m : 𝓘)
    (Ψ : 𝓘 →*₀ ℂ) (hr : IsRayCharacter f Ψ) (hq : ∀ a, Ψ a = 0 ∨ Ψ a^2 = 1)
    (W H : ℝ → ℂ) (i : Bool) {X K : ℝ} (hX : 0 < X) (hK : 0 ≤ K)
    (hF : Summable fun j : NZ => Ψ j.val * (if i then H else W) (absNorm j.val/X)) :
    let F := fun j : 𝓘 => if IsCoprime j m then Ψ j * (if i then H else W) (absNorm j/X) else 0
    (∑' j : NZ, F j.val) = squareHead W H i Ψ f m s X K + largePart hs K F := by
  intro F
  have hsum : Summable fun j : NZ => F j.val := Summable.of_norm_bounded hF.norm fun j => by
    dsimp only [F]; split_ifs <;> simp <;> positivity
  rw [sum_head_add_large hs hK F hsum, squareHead_eq hs m Ψ hr hq W H i hX _ (fun _ ha =>
    ((mem_cutoff hK).mp ha).2) hF]
  rfl

variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))

/-- The kernel of [(9)](../../../../docs/gl-sieve/report.md#eq-9 "Report, §4") at a supported reduced pair equals the dual heads plus
the first dual tails minus the direct head. Each dual scale retains N(e). -/
theorem kummerCutoffIdentity {W H : ℝ → ℂ} (fe : QuadraticHeckeSummation k W H)
    (ht : KummerTameConductor S x B.local) (ray : KummerRayRealisation x B π S)
    {b c : 𝓘} (hb : Squarefree b) (hc : Squarefree c) (hbc : IsCoprime b c)
    (hg : IsCoprime (b*c) (badRadical S)) (hn : b*c ≠ 1)
    (hcl : ∀ v ∈ S, kummerClass x b v = kummerClass x c v)
    {m : 𝓘} (hm : Squarefree m) {M K : ℝ} (hM : 0 < M) (hK : 0 ≤ K) :
    let s := badRadical S
    let hs := squarefree_badRadical S
    let F : ℝ := absNorm (b*c)
    let Ψ := kummerIdealCharacter x B π (b*c)
    largePart hs K (fun j => if IsCoprime j m then Ψ j * W (absNorm j/M) else 0) =
      (∑ e ∈ idealDivisors m, mu e * Ψ e * (M/(absNorm e*√F) : ℝ) *
          (squareHead W H true Ψ (b*c) 1 s (absNorm e*F/M) K +
            largePart hs K (fun j => Ψ j * H (absNorm j/(absNorm e*F/M))))) -
        squareHead W H false Ψ (b*c) m s M K := by
  intro s hs F Ψ
  have hr := ray (b*c) (squarefree_mul_iff.mpr ⟨hbc.isRelPrime,hb,hc⟩) hg
  rw [kummerConductor_of_same_profile S x B.local ht hb hc hbc (avoids_badRadical hg) hcl] at hr
  have hq := kummerQuadratic x B π (b*c)
  have hsumm := fe.choose_spec.2 _ _ hr hq (primitive_nonprincipal hr hn)
  have hd := head_add_large hs m Ψ hr.1 hq W H false hM hK (hsumm M hM).1
  simp only [Bool.false_eq_true, ↓reduceIte] at hd
  have heq := ((kummerPairSummation x B π S fe ht ray).choose_spec.2 hb hc hbc hg hn hcl m hm M hM).1
  rw [← sub_eq_of_eq_add' hd, heq]
  congr 1
  apply sum_congr rfl
  intro e he
  have he₀ := ne_zero_of_dvd_ne_zero hm.ne_zero ((mem_idealDivisors hm.ne_zero).mp he)
  have hE : 0 < (absNorm e : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr he₀)
  have hF : 0 < F := by dsimp [F]; exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr (mul_ne_zero hb.ne_zero hc.ne_zero))
  have scale (n : ℝ) : M/absNorm e*n/F = n/((absNorm e : ℝ)*F/M) := by field_simp
  have hdual := (hsumm (M/absNorm e) (div_pos hM hE)).2.1
  change Summable (fun j : NZ => Ψ j.val * H (M/absNorm e*absNorm j.val/F)) at hdual
  simp_rw [scale] at hdual
  have hh := head_add_large hs 1 Ψ hr.1 hq W H true (div_pos (mul_pos hE hF) hM) hK hdual
  simp only [isCoprime_one_right, ↓reduceIte] at hh
  congr 1
  rw [← hh]
  apply tsum_congr
  intro j
  congr 2
  change M*absNorm j.val/((absNorm e : ℝ)*F) = (absNorm j.val : ℝ)/((absNorm e : ℝ)*F/M)
  field_simp

/-- Rapid decay in [(8)](../../../../docs/gl-sieve/report.md#eq-8 "Report, §4") for H(x²) gives rapid decay for H at every integer order. -/
theorem rapid_dualWeight {W H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (summ : SquareWeightSummation k W H J) : RapidAtInfinity H := by
  intro n
  obtain ⟨C,hC,h⟩ := summ.2.1 true (2*n)
  refine ⟨C,hC,fun y hy => ?_⟩
  have hroot : 1 ≤ √y := by rwa [Real.one_le_sqrt]
  have hh := h _ hroot
  simpa only [squareWeight, ↓reduceIte, pow_mul, Real.sq_sqrt (zero_le_one.trans hy)] using hh

/-- The first dual tail, uniformly in the conductor and in the choice of
quadratic ideal character, for K/X ≥ 1. -/
theorem largePart_tail {H : ℝ → ℂ} (rapid : RapidAtInfinity H) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {s : 𝓘} (hs : Squarefree s) (K X : ℝ), 1 ≤ K → 0 < X → X ≤ K →
      ∀ Ψ : 𝓘 → ℂ, (∀ j, ‖Ψ j‖ ≤ 1) →
      ‖largePart hs K (fun j => Ψ j * H (absNorm j/X))‖ ≤ C * X / (K/X)^(n+1) := by
  obtain ⟨C,hC,h⟩ := weightedIdealTail_le k rapid n
  refine ⟨C,hC,?_⟩
  intro s hs K X hK hX hXK Ψ hΨ
  have h₁ : 1 ≤ X⁻¹*K := by rwa [← div_eq_inv_mul, le_div_iff₀ hX, one_mul]
  have ht := (h X⁻¹ K (inv_pos.mpr hX) hK h₁ (fun j => K < (absNorm (goodSquarefreePart hs j) : ℝ))
    (fun j hj => hj.le.trans (Nat.cast_le.mpr (Nat.le_of_dvd
      (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr j.prop)) (map_dvd absNorm (goodSquarefreePart_dvd hs j)))))
    (fun j => Ψ j.val) (fun j => hΨ j.val)).2
  simp only [← div_eq_inv_mul, largePart] at ht ⊢
  exact (div_le_iff₀ hX).mp ht |>.trans_eq (by ring)

end Masullo.QRH.MeanSquare.General
