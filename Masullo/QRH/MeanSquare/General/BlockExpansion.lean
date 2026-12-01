import Masullo.QRH.MeanSquare.General.ErrorIdentification

/-! # Row blocks of the direct and dual heads of [(9)](../../../../docs/gl-sieve/report.md#eq-9 "Report, §4") -/

noncomputable section
open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)

private lemma direct_headSum {s g : 𝓘} (hs : s ≠ 0) {K : ℝ} (hK : 0 ≤ K)
    (Ψ : 𝓘 →*₀ ℂ) (G : 𝓘 → 𝓘 → ℂ) :
    headSum s (s*g) K Ψ G = ∑ a ∈ sieveIdeals s K, if IsCoprime a g then Ψ a*G 1 a else 0 := by
  unfold headSum
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  have hac := ((mem_cutoff hK).mp ha).2.2
  simp_rw [IsCoprime.mul_left_iff, IsCoprime.mul_right_iff (x := a), and_iff_right hac]
  by_cases hg : IsCoprime a g
  · simp only [hg,and_true,↓reduceIte,← sum_filter,directDivisors hs,sum_singleton,one_mul]
  · simp [hg]

/-- Bounds for the two reduced matrices in [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4"), indexed by the dyadic row and
column-divisor scales. -/
structure RowSieveBounds (s : 𝓘) (H : 𝓘 → 𝓘 → ℂ) (P : ℝ) where
  L : ℕ → ℕ → ℝ
  bound : ∀ j i, i ∈ range (Nat.size ⌊2*P⌋₊) → 0 ≤ L j i ∧
    SieveBound (sieveIdeals s (2*2^j)) (sieveIdeals s (2*P/2^i)) H (L j i)

variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S
local notation "β" => fun a b => goodIdealCharacter x B π b a
variable {W H : ℝ → ℂ} {J : Bool → ℝ → ℂ} (summ : SquareWeightSummation k W H J)
variable {P K : ℝ} (hP : 0 < P) (hK : 0 ≤ K) (U : RowSieveBounds (badRadical S) (fun a b => goodIdealCharacter x B π b a) P)

def kummerRowBlock (j : ℕ) : ErrorBlock s₀ β :=
  ErrorBlock.ofCutoffBounds hP (rowBlock s₀ K j) (rowBlock_subset s₀ hK j) (fun _ => rowBlock_lower s₀ hK)
    (U.L j) (U.bound j)

variable {g : Ideal (𝓞 k)} (hg : Squarefree g) {M Ξ : ℝ} (hM : 0 < M) (hΞ : 0 < Ξ) (w : Ideal (𝓞 k) → ℂ)
local notation "Q" => kummerRowBlock x B π S hP hK U

def kummerRowData (j : ℕ) : (Q j).FixedGcdData :=
  kummerFixedGcdData x B π S summ (Q j) (by change 0 < (2:ℝ)^j; positivity) hg hM hΞ w

local notation "D" => kummerRowData x B π S summ hP hK U hg hM hΞ w

theorem directHead_eq_blocks (secondary : Bool) (Ψ : 𝓘 →*₀ ℂ) (p : 𝓘 × 𝓘) :
    let i := if secondary then FixedGcdError.directSecondary else .directExcess
    errorHead s₀ (s₀*g) (p.1*p.2) M K Ψ i (halfMoment k W) 0 (J false)
      (lowerThreshold s₀ false P M 1 Ξ) (upperThreshold false P M 1 Ξ) (secondaryCutoff s₀ Ξ) =
      ∑ j ∈ range (Nat.size ⌊K⌋₊), (D j).directPairPiece secondary Ψ p := by
  intro i
  unfold errorHead
  rw [direct_headSum (squarefree_badRadical S).ne_zero hK, ← sum_rowBlocks s₀ hK]
  apply sum_congr rfl
  intro j _
  unfold ErrorBlock.FixedGcdData.directPairPiece
  change _ = ∑ a ∈ (rowBlock s₀ K j).filter (IsCoprime · g), _
  rw [sum_filter]
  apply sum_congr rfl
  intro a ha
  have he := (mem_filter.mp ha).2
  by_cases hc : IsCoprime a g
  · simp only [hc,↓reduceIte,one_mul]
    congr 1
    apply sum_congr rfl
    intro r _
    congr 1
    cases secondary <;> simp [i,kummerRowData,kummerFixedGcdData,kummerRowBlock,
      ErrorBlock.ofCutoffBounds,ErrorBlock.FixedGcdData.lowerCut,ErrorBlock.FixedGcdData.upperCut,
      ErrorBlock.FixedGcdData.scale,FixedGcdError.dual,lowerThreshold,upperThreshold,rowScale,rowSize,
      secondaryCutoff,he]
  · simp [hc]

theorem dualHead_eq_blocks (i : FixedGcdError) (hi : i.dual = true) (Ψ : 𝓘 →*₀ ℂ) (p : 𝓘 × 𝓘) (e : 𝓘) :
    let F : ℝ := absNorm (p.1*p.2)
    firstCoeff Ψ M F e * errorHead s₀ 1 (p.1*p.2) (absNorm e*F/M) K Ψ i (halfMoment k W)
      (zeroResidue k W true) (J true) (lowerThreshold s₀ true P M (absNorm e) Ξ)
      (upperThreshold true P M (absNorm e) Ξ) (secondaryCutoff s₀ Ξ) =
      ∑ j ∈ range (Nat.size ⌊K⌋₊), ∑ d ∈ idealDivisors s₀, mu e*(D j).dualPairPiece i Ψ p e d := by
  intro F
  unfold errorHead headSum
  simp only [one_mul,isCoprime_one_right,↓reduceIte,mul_sum]
  rw [sum_comm (s := range (Nat.size ⌊K⌋₊)) (t := idealDivisors s₀)]
  apply sum_congr rfl
  intro d _
  rw [← sum_rowBlocks s₀ hK]
  apply sum_congr rfl
  intro j _
  unfold ErrorBlock.FixedGcdData.dualPairPiece
  simp only [mul_sum]
  apply sum_congr rfl
  intro a ha
  have he := (mem_filter.mp ha).2
  apply sum_congr rfl
  intro r _
  simp only [firstCoeff, map_mul, Nat.cast_mul, kummerRowData, kummerFixedGcdData,kummerRowBlock,
    ErrorBlock.ofCutoffBounds,ErrorBlock.FixedGcdData.lowerCut,ErrorBlock.FixedGcdData.upperCut,
    ErrorBlock.FixedGcdData.scale,hi,lowerThreshold,upperThreshold,rowScale,rowSize,
    secondaryCutoff,he,↓reduceIte,F]
  rw [div_div]
  ring

/-- One of the five retained errors of a coprime column pair, with the
first Poisson prefactor on each dual divisor. -/
def pairHeadError (s g : 𝓘) (P M K Ξ : ℝ) (W : ℝ → ℂ) (J : Bool → ℝ → ℂ)
    (i : FixedGcdError) (Ψ : 𝓘 →*₀ ℂ) (p : 𝓘 × 𝓘) : ℂ :=
  let f := p.1*p.2
  let F : ℝ := absNorm f
  if i.dual then ∑ e ∈ idealDivisors (s*g), firstCoeff Ψ M F e *
    errorHead s 1 f (absNorm e*F/M) K Ψ i (halfMoment k W) (zeroResidue k W true) (J true)
      (lowerThreshold s true P M (absNorm e) Ξ) (upperThreshold true P M (absNorm e) Ξ) (secondaryCutoff s Ξ)
  else errorHead s (s*g) f M K Ψ i (halfMoment k W) 0 (J false)
    (lowerThreshold s false P M 1 Ξ) (upperThreshold false P M 1 Ξ) (secondaryCutoff s Ξ)

theorem pairHeadError_eq_blocks (i : FixedGcdError) (Ψ : 𝓘 →*₀ ℂ) (p : 𝓘 × 𝓘) :
    pairHeadError s₀ g P M K Ξ W J i Ψ p =
      ∑ j ∈ range (Nat.size ⌊K⌋₊), (D j).pairError i Ψ p := by
  unfold pairHeadError ErrorBlock.FixedGcdData.pairError
  by_cases hi : i.dual = true
  · simp only [hi,↓reduceIte]
    simp only [show ∀ j, (D j).g = g from fun _ => rfl]
    rw [sum_comm (s := range (Nat.size ⌊K⌋₊)) (t := idealDivisors (s₀*g))]
    exact sum_congr rfl fun e _ => dualHead_eq_blocks x B π S summ hP hK U hg hM hΞ w i hi Ψ p e
  · cases i <;> try contradiction
    · exact directHead_eq_blocks x B π S summ hP hK U hg hM hΞ w false Ψ p
    · exact directHead_eq_blocks x B π S summ hP hK U hg hM hΞ w true Ψ p

/-- After summation with the original coefficients, each error of the retained
heads is exactly the sum of the arithmetic errors bounded in [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4"). -/
theorem sum_pairHeadError (i : FixedGcdError) (Ψ : 𝓘 × 𝓘 → 𝓘 →*₀ ℂ) :
    (∑ p ∈ coprimePairs s₀ P, w p.1*star (w p.2) * pairHeadError s₀ g P M K Ξ W J i (Ψ p) p) =
      ∑ j ∈ range (Nat.size ⌊K⌋₊), (D j).arithmeticError i (fun p => Ψ p) := by
  simp_rw [pairHeadError_eq_blocks x B π S summ hP hK U hg hM hΞ w, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun j _ => ((D j).arithmeticError_eq_pairError i _).symm

end Masullo.QRH.MeanSquare.General
