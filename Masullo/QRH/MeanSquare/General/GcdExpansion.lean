import Masullo.QRH.MeanSquare.General.BlockExpansion
import Masullo.QRH.MeanSquare.General.GcdSum

/-! # The two integrals and five arithmetic errors of the original fixed-gcd sum -/

noncomputable section
open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)

def pairIntegral (s g f : 𝓘) (M K : ℝ) (Ψ : 𝓘 →*₀ ℂ) (A : ℂ) : ℂ :=
  let F : ℝ := absNorm f
  (∑ e ∈ idealDivisors (s*g), firstCoeff Ψ M F e * integralHead s 1 f (absNorm e*F/M) K Ψ A) -
    integralHead s (s*g) f M K Ψ A

def signedErrors (E : FixedGcdError → ℂ) : ℂ :=
  -E .dualExcess - E .dualConstant + E .dualSecondary + E .directExcess - E .directSecondary

def pairTail (s m f : 𝓘) (M K Ξ C : ℝ) (n : ℕ) (Ψ : 𝓘 →*₀ ℂ) : ℝ :=
  let F : ℝ := absNorm f
  let X (e : 𝓘) := (absNorm e : ℝ)*F/M
  let D := ((idealDivisors s).card : ℝ)*(sieveIdeals s K).card*(C/Ξ^(n+1))
  (∑ e ∈ idealDivisors m, ‖firstCoeff Ψ M F e‖ *
    (D*(idealDivisors f).card + C*X e/(K/X e)^(n+1))) + D*(idealDivisors (m*f)).card

private lemma five_signs (a b c d e f g : ℂ) :
    a-b-c+d-(e-f+g) = a-e+(-b-c+d+f-g) := by ring

private theorem retained_eq (s g : 𝓘) (P M K Ξ : ℝ) (W : ℝ → ℂ) (J : Bool → ℝ → ℂ)
    (p : 𝓘 × 𝓘) (Ψ : 𝓘 →*₀ ℂ) :
    let f := p.1*p.2
    let F : ℝ := absNorm f
    let L := secondaryCutoff s Ξ
    (∑ e ∈ idealDivisors (s*g), firstCoeff Ψ M F e *
      retainedHead W J s 1 f (absNorm e*F/M) K Ψ true (lowerThreshold s true P M (absNorm e) Ξ)
        (upperThreshold true P M (absNorm e) Ξ) L) -
      retainedHead W J s (s*g) f M K Ψ false (lowerThreshold s false P M 1 Ξ)
        (upperThreshold false P M 1 Ξ) L =
      pairIntegral s g f M K Ψ (halfMoment k W) +
        signedErrors (fun i => pairHeadError s g P M K Ξ W J i Ψ p) := by
  dsimp only [retainedHead,pairIntegral,signedErrors,pairHeadError,excessIndex,secondaryIndex,
    FixedGcdError.dual,Bool.false_eq_true,↓reduceIte,sub_zero]
  simp only [Bool.false_eq_true,ite_true,ite_false,sub_zero,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,show zeroResidue k W false = 0 from rfl]
  exact five_signs ..

lemma shellDivisor_good {s g : 𝓘} {N : ℝ} (hN : 0 ≤ N) (hg : g ∈ shellDivisors s N) :
    Squarefree g ∧ IsCoprime g s ∧ (absNorm g : ℝ) ≤ 2*N := by
  obtain ⟨q,hq,hd⟩ := mem_biUnion.mp hg
  obtain ⟨-,hn,hs,hc⟩ := (mem_shell hN).mp hq
  have hd' := (mem_idealDivisors hs.ne_zero).mp hd
  exact ⟨hs.squarefree_of_dvd hd',hc.of_isCoprime_of_dvd_left hd',
    (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hs.ne_zero))
      (map_dvd absNorm hd'))).trans hn⟩

variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S
local notation "β" => fun a b => goodIdealCharacter x B π b a

lemma reduced_support {N : ℝ} (hN : 0 ≤ N) {g b : 𝓘} {u : (v : S) → Units.ModPow (v.val.adicCompletion k) 2}
    {z : 𝓘 → ℂ} (hw : reducedCoeff s₀ N (kummerProfile x S) g u z b ≠ 0) :
    IsCoprime g b ∧ kummerProfile x S (g*b) = u := by
  by_cases h : g*b ∈ shell s₀ N ∧ kummerProfile x S (g*b) = u
  · exact ⟨isCoprime_iff_gcd.mpr (isUnit_iff_eq_one.mp ((squarefree_mul_iff.mp
      ((mem_shell hN).mp h.1).2.2.1).1 (gcd_dvd_left g b) (gcd_dvd_right g b))),h.2⟩
  · simp [reducedCoeff,h] at hw

lemma reduced_profile {N : ℝ} (hN : 0 ≤ N) {g b c : 𝓘} (hg : g ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    {u : (v : S) → Units.ModPow (v.val.adicCompletion k) 2} {z : 𝓘 → ℂ}
    (hw : reducedCoeff s₀ N (kummerProfile x S) g u z b ≠ 0)
    (hv : reducedCoeff s₀ N (kummerProfile x S) g u z c ≠ 0) (v) (hvS : v ∈ S) :
    kummerClass x b v = kummerClass x c v := by
  have eq := congrFun ((reduced_support x S hN hw).2.trans (reduced_support x S hN hv).2.symm) ⟨v,hvS⟩
  exact mul_left_cancel ((kummerClass_mul x hg hb v).symm.trans (eq.trans (kummerClass_mul x hg hc v)))

/-- Expansion of [(9)](../../../../docs/gl-sieve/report.md#eq-9 "Report, §4") on a full gcd fibre. The errors are the five arithmetic
sums of [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4"), and the right side counts every truncation remainder with its
original coefficient. -/
theorem fixedGcdExpansion {W H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (fe : QuadraticHeckeSummation k W H) (summ : SquareWeightSummation k W H J)
    (ht : KummerTameConductor S x B.local) (ray : KummerRayRealisation x B π S) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {M N K Ξ : ℝ} (hM : 0 < M) (hN : 0 ≤ N) (hK : 1 ≤ K) (hΞ : 1 ≤ Ξ)
      {g : 𝓘} (hgs : g ∈ shellDivisors s₀ N),
      let P := N/(absNorm g : ℝ)
      ∀ (hP : 1 ≤ P) (U : RowSieveBounds s₀ β P) (u : (v : S) → Units.ModPow (v.val.adicCompletion k) 2)
        (z : 𝓘 → ℂ),
      (∀ p ∈ coprimePairs s₀ P, ∀ e ∈ idealDivisors (s₀*g),
        (absNorm e : ℝ)*absNorm (p.1*p.2)/M ≤ K) →
      let w := reducedCoeff s₀ N (kummerProfile x S) g u z
      let Ψ (p : 𝓘 × 𝓘) := kummerIdealCharacter x B π (p.1*p.2)
      let D := kummerRowData x B π S summ (zero_lt_one.trans_le hP) (zero_le_one.trans hK) U
        (shellDivisor_good hN hgs).1 hM (zero_lt_one.trans_le hΞ) w
      let err := fun i => ∑ j ∈ range (Nat.size ⌊K⌋₊), (D j).arithmeticError i (fun p => Ψ p)
      ‖fixedGcdSum x B π S W M N K g u z -
        ((∑ p ∈ coprimePairs s₀ P, w p.1*star (w p.2)*pairIntegral s₀ g (p.1*p.2) M K (Ψ p) (halfMoment k W)) +
          signedErrors err)‖ ≤ ∑ p ∈ coprimePairs s₀ P, ‖w p.1*star (w p.2)‖ * pairTail s₀ (s₀*g) (p.1*p.2) M K Ξ C n (Ψ p) := by
  obtain ⟨C,hC,expand⟩ := kummerPairExpansion x B π S fe summ ht ray n
  refine ⟨C,hC,?_⟩
  intro M N K Ξ hM hN hK hΞ g hgs P hP U u z rangeX w Ψ D err
  have hP₀ := zero_lt_one.trans_le hP
  have hg := shellDivisor_good hN hgs
  have hs := squarefree_badRadical S
  let ps := coprimePairs s₀ P
  let F (p : 𝓘 × 𝓘) := largePart hs K (fun a => if IsCoprime a (s₀*g) then Ψ p a * W (absNorm a/M) else 0)
  let I (p : 𝓘 × 𝓘) := pairIntegral s₀ g (p.1*p.2) M K (Ψ p) (halfMoment k W)
  let E (p : 𝓘 × 𝓘) (i : FixedGcdError) := pairHeadError s₀ g P M K Ξ W J i (Ψ p) p
  let c (p : 𝓘 × 𝓘) := w p.1*star (w p.2)
  have eq (i : FixedGcdError) : (∑ p ∈ ps, c p*E p i) = err i :=
    sum_pairHeadError x B π S summ hP₀ (zero_le_one.trans hK) U hg.1 hM (zero_lt_one.trans_le hΞ) w i Ψ
  have comb : (∑ p ∈ ps, c p*(I p+signedErrors (E p))) = (∑ p ∈ ps, c p*I p) + signedErrors err := by
    simp only [signedErrors,mul_add,mul_sub,mul_neg,sum_add_distrib,sum_sub_distrib,sum_neg_distrib,eq]
  change ‖(∑ p ∈ ps, c p*F p) - ((∑ p ∈ ps, c p*I p) + signedErrors err)‖ ≤ _
  rw [← comb,← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro p hp
  rw [← mul_sub,norm_mul]
  by_cases hb : w p.1 = 0
  · simp [c,hb]
  by_cases hc : w p.2 = 0
  · simp [c,hc]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg (c p))
  obtain ⟨hp',co⟩ := mem_filter.mp hp
  obtain ⟨hb',hc'⟩ := mem_product.mp hp'
  obtain ⟨lb,ub,bs,bg⟩ := (mem_shell hP₀.le).mp hb'
  obtain ⟨lc,uc,cs,cg⟩ := (mem_shell hP₀.le).mp hc'
  have hF : (absNorm (p.1*p.2) : ℝ) = (absNorm p.1 : ℝ)*absNorm p.2 := by rw [map_mul,Nat.cast_mul]
  have lo : P^2 ≤ (absNorm (p.1*p.2) : ℝ) := by rw [hF,sq]; exact mul_le_mul lb.le lc.le hP₀.le (by positivity)
  have hi : (absNorm (p.1*p.2) : ℝ) ≤ 4*P^2 := by rw [hF]; nlinarith [mul_le_mul ub uc (by positivity) (by positivity)]
  have hn : p.1*p.2 ≠ 1 := by
    intro he
    rw [he,map_one,Nat.cast_one] at hF
    nlinarith [mul_lt_mul_of_pos_left (hP.trans_lt lc) (hP₀.trans lb)]
  have hm := squarefree_mul_iff.mpr ⟨hg.2.1.symm.isRelPrime,hs,hg.1⟩
  have cop := (bg.symm.mul_right cg.symm).mul_left
    ((reduced_support x S hN hb).1.mul_right (reduced_support x S hN hc).1)
  have hh := expand bs cs co (bg.mul_left cg) hn (reduced_profile x S hN hg.1.ne_zero bs.ne_zero cs.ne_zero hb hc)
    hm cop M K Ξ (secondaryCutoff s₀ Ξ) hM hK hΞ _ _ _ _
    (headRanges_of_shell hs false hP₀ hM zero_lt_one lo hi (zero_le_one.trans hK) hΞ)
    (fun e he => ⟨rangeX p hp e he,headRanges_of_shell hs true hP₀ hM
      (show 0 < (absNorm e : ℝ) by exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr
        (ne_zero_of_dvd_ne_zero hm.ne_zero ((mem_idealDivisors hm.ne_zero).mp he)))) lo hi (zero_le_one.trans hK) hΞ⟩)
  rw [retained_eq] at hh
  exact hh

end Masullo.QRH.MeanSquare.General
