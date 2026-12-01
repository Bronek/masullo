import Masullo.QRH.MeanSquare.General.FiveErrors
import Masullo.QRH.MeanSquare.General.MainTerm
import Masullo.QRH.MeanSquare.General.IdealTail

/-! # The two ideal summations and their application at the divisors in [(11)](../../../../docs/gl-sieve/report.md#eq-11 "Report, §4") -/

noncomputable section

open Classical NumberField Ideal Finset
open scoped ContDiff

namespace Masullo.QRH.MeanSquare.General

variable (k : Type) [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
local notation "𝓘₊" => {a : 𝓘 // a ≠ 0}

/-- The direct and dual kernels in [(8)](../../../../docs/gl-sieve/report.md#eq-8 "Report, §4") are evaluated on the squares of their arguments. -/
def squareWeight (W H : ℝ → ℂ) (dual : Bool) (x : ℝ) := (if dual then H else W) (x^2)

def halfMoment (W : ℝ → ℂ) : ℂ := dedekindZeta_residue k * mellin W (1/2) / 2

def zeroResidue (W : ℝ → ℂ) (dual : Bool) : ℂ :=
  if dual then -(2 : ℂ)^(Fintype.card (InfinitePlace k) - 1) * dedekindZeta_residue k * mellin W 1 else 0

/-- Equation [(7)](../../../../docs/gl-sieve/report.md#eq-7 "Report, §4") on nonzero ideals, for the fixed weight and its dual. L. Goldmakher
and B. Louvel, *A quadratic large sieve inequality over number fields*, arXiv:1112.1642v2,
§3, (3.1), p. 5, and Lemma 3.2, p. 6. We use its quadratic root-number-one form
and the scale-uniform bound derived in §1 of the archimedean appendix following [(A2)](../../../../docs/gl-sieve/archimedean.md#eq-a2 "Archimedean, §1").
Every character χ here has trivial infinite type and hence the gamma factor of
the Dedekind zeta function of k. For fixed k and W, the same dual kernel H serves every χ. -/
def QuadraticHeckeSummation (W H : ℝ → ℂ) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ (f : 𝓘) (χ : 𝓘 →*₀ ℂ), IsPrimitiveRayCharacter f χ →
    (∀ a, χ a = 0 ∨ χ a ^ 2 = 1) → (∃ a, χ a ≠ 0 ∧ χ a ≠ 1) →
    ∀ U : ℝ, 0 < U →
      let F : ℝ := absNorm f
      let A := fun a : 𝓘₊ => χ a.val * W (absNorm a.val/U)
      let B := fun a : 𝓘₊ => χ a.val * H (U*absNorm a.val/F)
      Summable A ∧ Summable B ∧ (∑' a, A a) = (U/√F : ℝ) * ∑' a, B a ∧
        ‖∑' a, A a‖ ≤ C*√F

/-- The square-weight formula [(8)](../../../../docs/gl-sieve/report.md#eq-8 "Report, §4") and kernel bounds [(A6)](../../../../docs/gl-sieve/archimedean.md#eq-a6 "Archimedean, §1") replace
Goldmakher and Louvel's Lemma 3.1. The unpublished archimedean appendix derives
this entire hypothesis in [(A1)](../../../../docs/gl-sieve/archimedean.md#eq-a1 "Archimedean, §1"), [(A3)](../../../../docs/gl-sieve/archimedean.md#eq-a3 "Archimedean, §1")–[(A6)](../../../../docs/gl-sieve/archimedean.md#eq-a6 "Archimedean, §1"), using Goldmakher and Louvel,
*A quadratic large sieve inequality over number fields*, arXiv:1112.1642v2, §3,
(3.6)–(3.7), p. 6 (Dedekind zeta), and R. Askey and R. Roy, *Gamma Function*,
NIST Handbook, §5.11(i), (5.11.3), (5.11.9), pp. 140–141 (Stirling). The residue at zero
for the transformed square weight is the one derived in [(A4)](../../../../docs/gl-sieve/archimedean.md#eq-a4 "Archimedean, §1"). Rapid decay of
both square weights at infinity uses compact support of W and [(A1)](../../../../docs/gl-sieve/archimedean.md#eq-a1 "Archimedean, §1"). -/
def SquareWeightSummation (W H : ℝ → ℂ) (J : Bool → ℝ → ℂ) : Prop :=
  let r := Fintype.card (InfinitePlace k) - 1
  (∀ (i : Bool) (U : ℝ), 0 < U →
    let A := fun a : 𝓘₊ => squareWeight W H i (absNorm a.val/U)
    let B := fun a : 𝓘₊ => J i (U*absNorm a.val)
    Summable A ∧ Summable B ∧ (∑' a, A a) =
      halfMoment k W * U + zeroResidue k W i + U * ∑' a, B a) ∧
  (∀ i, RapidAtInfinity (squareWeight W H i)) ∧
  (∀ i, ContDiff ℝ ∞ (fun y => J i (Real.exp y))) ∧
    ∀ (j : ℕ) (σ : ℝ), 0 < σ → ∃ C ≥ (0 : ℝ), ∀ (i : Bool) (y : ℝ),
      ‖iteratedDeriv j (fun t => J i (Real.exp t)) y‖ ≤
        C * (if y ≤ 0 then (1+(-y))^r else Real.exp (-σ*y))

variable {k}

/-- A single constant from [(A6)](../../../../docs/gl-sieve/archimedean.md#eq-a6 "Archimedean, §1") controls both kernels and the first two
logarithmic derivatives in [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4"). -/
theorem SquareWeightSummation.logBounds {W H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (h : SquareWeightSummation k W H J) :
    ∃ C ≥ (0 : ℝ), ∀ i, LogKernelBound (J i) (Fintype.card (InfinitePlace k) - 1) C := by
  let r := Fintype.card (InfinitePlace k) - 1
  have hb (j : ℕ) : ∃ C ≥ (0 : ℝ), ∀ i y,
      ‖iteratedDeriv j (fun t => J i (Real.exp t)) y‖ ≤ C*(1+max 0 (-y))^r := by
    obtain ⟨C,hC,hb⟩ := h.2.2.2 j 1 zero_lt_one
    refine ⟨C,hC,fun i y => (hb i y).trans (mul_le_mul_of_nonneg_left ?_ hC)⟩
    split_ifs with hneg
    · simp [max_eq_right (neg_nonneg.mpr hneg), r]
    · simp [le_of_lt (lt_of_not_ge hneg)]
  obtain ⟨A,hA,ha⟩ := hb 0
  obtain ⟨B,hB,hb'⟩ := hb 1
  obtain ⟨C,hC,hc⟩ := hb 2
  refine ⟨A+B+C,by positivity,fun i => ⟨(h.2.2.1 i).of_le (by decide),fun y => ?_⟩⟩
  have hx : 0 ≤ (1+max 0 (-y))^r := by positivity
  refine ⟨?_,?_,?_⟩
  · exact (by simpa using ha i y : ‖J i (Real.exp y)‖ ≤ _).trans (mul_le_mul_of_nonneg_right (by linarith) hx)
  · exact (by simpa using hb' i y : ‖deriv (fun t => J i (Real.exp t)) y‖ ≤ _).trans (mul_le_mul_of_nonneg_right (by linarith) hx)
  · exact (by simpa [iteratedDeriv_succ] using hc i y : ‖deriv (deriv (fun t => J i (Real.exp t))) y‖ ≤ _).trans
      (mul_le_mul_of_nonneg_right (by linarith) hx)

theorem SquareWeightSummation.rapid {W H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (h : SquareWeightSummation k W H J) (i : Bool) : RapidAtInfinity (J i) := by
  intro n
  obtain ⟨C,hC,hb⟩ := h.2.2.2 0 (n+1) (by positivity)
  refine ⟨C,hC,fun x hx => ?_⟩
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have he := hb i (Real.log x)
  simp only [iteratedDeriv_zero, Real.exp_log hx₀] at he
  rcases hx.eq_or_lt with rfl | hx'
  · simpa using he
  · rw [ite_eq_right (not_le.mpr (Real.log_pos hx'))] at he
    rw [neg_mul, Real.exp_neg, mul_comm ((n:ℝ)+1) (Real.log x), Real.exp_mul, Real.exp_log hx₀,
      ← Nat.cast_add_one, Real.rpow_natCast, ← div_eq_mul_inv] at he
    exact he.trans (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_right₀ hx (by omega)))

/-- Removing coprimality by Möbius inversion over a squarefree ideal. The test
may already include a character. Multiplication by a nonzero divisor reindexes
its multiples among integral ideals, in every ideal class. -/
theorem coprimeTsum_eq {m : 𝓘} (hm : Squarefree m) (F : 𝓘 → ℂ)
    (hF : Summable fun a : 𝓘₊ => F a.val) :
    (∑' a : 𝓘₊, if IsCoprime a.val m then F a.val else 0) =
      ∑ d ∈ idealDivisors m, mu d * ∑' a : 𝓘₊, F (d*a.val) := by
  let G (d : 𝓘) (a : 𝓘₊) := if d ∣ a.val then F a.val else 0
  have pt (a : 𝓘₊) : (if IsCoprime a.val m then F a.val else 0) =
      ∑ d ∈ idealDivisors m, mu d * G d a := by
    have he := congrArg (· * F a.val) (sum_idealDivisors_moebius hm.ne_zero hm a.val)
    rw [sum_mul] at he
    convert he.symm using 1
    · split_ifs <;> simp
    · apply sum_congr rfl
      intro d hd
      simp only [G, mu]
      split_ifs <;> simp
  have hs (d : 𝓘) : Summable fun a : 𝓘₊ => mu d * G d a := by
    apply Summable.mul_left
    exact hF.indicator {a : 𝓘₊ | d ∣ a.val}
  rw [tsum_congr pt, Summable.tsum_finsetSum fun d _ => hs d]
  apply sum_congr rfl
  intro d hd
  rw [tsum_mul_left]
  congr 1
  have hd₀ := ne_zero_of_dvd_ne_zero hm.ne_zero ((mem_idealDivisors hm.ne_zero).mp hd)
  let g (a : 𝓘₊) : 𝓘₊ := ⟨d*a.val, mul_ne_zero hd₀ a.property⟩
  have inj : Function.Injective g := fun _ _ h => Subtype.ext (mul_left_cancel₀ hd₀ (congrArg Subtype.val h))
  rw [← inj.tsum_eq (f := G d)]
  · apply tsum_congr
    intro a
    simp [g, G]
  · intro a ha
    have h : d ∣ a.val := by
      by_contra h
      exact ha (by simp [G, h])
    obtain ⟨q, hq⟩ := h
    have hq₀ : q ≠ 0 := fun h₀ => a.property (by simp [hq, h₀])
    exact ⟨⟨q, hq₀⟩, Subtype.ext hq.symm⟩

private lemma norm_ratio_mul (d a : 𝓘) (V : ℝ) :
    (absNorm (d*a) : ℝ) / V = absNorm a / (V/absNorm d) := by
  rw [map_mul, Nat.cast_mul, div_div_eq_mul_div, mul_comm]

/-- The complete (untruncated) square sum [(11)](../../../../docs/gl-sieve/report.md#eq-11 "Report, §4"), with its common half-moment,
signature-dependent residue at zero and dual ideal sum. -/
theorem coprimeSquareSummation {W H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (h : SquareWeightSummation k W H J) (i : Bool) {m : 𝓘} (hm : Squarefree m)
    {V : ℝ} (hV : 0 < V) :
    (∑' a : 𝓘₊, if IsCoprime a.val m then squareWeight W H i (absNorm a.val/V) else 0) =
      halfMoment k W * V * eulerPhi m + zeroResidue k W i * ∑ d ∈ idealDivisors m, mu d +
      ∑ d ∈ idealDivisors m, mu d * (V/(absNorm d : ℝ) : ℝ) *
        ∑' a : 𝓘₊, J i ((V/absNorm d)*absNorm a.val) := by
  rw [coprimeTsum_eq hm (fun a => squareWeight W H i (absNorm a/V)) (h.1 i V hV).1]
  unfold eulerPhi
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro d hd
  have hd₀ := ne_zero_of_dvd_ne_zero hm.ne_zero ((mem_idealDivisors hm.ne_zero).mp hd)
  have hn : 0 < (absNorm d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hd₀)
  simp_rw [norm_ratio_mul]
  rw [(h.1 i _ (div_pos hV hn)).2.2]
  simp only [invNorm_apply, Complex.ofReal_div, Complex.ofReal_inv]
  ring

/-- The uniform off-diagonal estimate after excluding the divisors of a fixed
squarefree modulus. Its only arithmetic loss is the number of those divisors. -/
theorem coprimeTwistedBound {W H : ℝ → ℂ} (h : QuadraticHeckeSummation k W H) :
    ∃ C ≥ (0 : ℝ), ∀ (f : 𝓘) (χ : 𝓘 →*₀ ℂ), IsPrimitiveRayCharacter f χ →
      (∀ a, χ a = 0 ∨ χ a ^ 2 = 1) → (∃ a, χ a ≠ 0 ∧ χ a ≠ 1) →
      ∀ (m : 𝓘), Squarefree m → ∀ V : ℝ, 0 < V →
        ‖∑' a : 𝓘₊, if IsCoprime a.val m then χ a.val * W (absNorm a.val/V) else 0‖ ≤
          (idealDivisors m).card * (C*√(absNorm f : ℝ)) := by
  obtain ⟨C,hC,he⟩ := h
  refine ⟨C,hC,?_⟩
  intro f χ hp hq hnp m hm V hV
  have hχ (d : 𝓘) : ‖χ d‖ ≤ 1 := by
    rcases hq d with h | h
    · simp [h]
    · rcases sq_eq_one_iff.mp h with h | h <;> simp [h]
  rw [coprimeTsum_eq hm (fun a => χ a * W (absNorm a/V)) (he f χ hp hq hnp V hV).1]
  calc _ ≤ ∑ d ∈ idealDivisors m, ‖mu d * ∑' a : 𝓘₊, χ (d*a.val) * W (absNorm (d*a.val)/V)‖ := norm_sum_le _ _
       _ ≤ ∑ _d ∈ idealDivisors m, C*√(absNorm f : ℝ) := by
         apply sum_le_sum
         intro d hd
         have hd₀ := ne_zero_of_dvd_ne_zero hm.ne_zero ((mem_idealDivisors hm.ne_zero).mp hd)
         have hn : 0 < (absNorm d : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hd₀)
         simp_rw [norm_ratio_mul, map_mul, mul_assoc, tsum_mul_left, norm_mul]
         exact (mul_le_of_le_one_left (by positivity) (norm_mu_le d)).trans
           ((mul_le_of_le_one_left (norm_nonneg _) (hχ d)).trans (he f χ hp hq hnp _ (div_pos hV hn)).2.2.2)
       _ = _ := by simp

end Masullo.QRH.MeanSquare.General
