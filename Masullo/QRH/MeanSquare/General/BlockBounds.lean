import Masullo.QRH.MeanSquare.General.GcdExpansion
import Masullo.QRH.MeanSquare.General.RangeWeights

/-! # Substitution of [(13)](../../../../docs/gl-sieve/report.md#eq-13 "Report, §5") into the five fixed-gcd errors -/

noncomputable section
open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum UniqueFactorizationMonoid

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)

def transposedL (C η α A P : ℝ) (j : ℕ) := C*(2*A*(2*P/2^j))^η*(2*P/2^j+(2*A)^α)

theorem dyadicScale_le {X : ℝ} (hX : 0 ≤ X) {j : ℕ} (hj : j ∈ range (Nat.size ⌊X⌋₊)) :
    (2:ℝ)^j ≤ X :=
  (show (2:ℝ)^j ≤ (⌊X⌋₊ : ℝ) by exact_mod_cast Nat.lt_size.mp (mem_range.mp hj)).trans (Nat.floor_le hX)

variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S
local notation "β" => fun a b => goodIdealCharacter x B π b a

/-- One transposed bound gives admissible matrices on every row and
column-divisor scale; the constant is independent of both scales and of P. -/
theorem exists_rowSieveBounds (recip : KummerReciprocity x B π S) {α η : ℝ} (hα : 1 ≤ α)
    (hE : ShellExponent s₀ β α) (hη : 0 < η) :
    ∃ C ≥ (0:ℝ), ∀ P : ℝ, 1 ≤ P → ∃ U : RowSieveBounds s₀ β P,
      ∀ j, U.L j = transposedL C η α (2^j) P := by
  obtain ⟨C,hC,tr⟩ := kummerTransposedCutoff x B π S recip hα hη hE
  refine ⟨C,hC,fun P hP => ⟨⟨fun j => transposedL C η α (2^j) P,?_⟩,fun _ => rfl⟩⟩
  intro j i hi
  have hY := (one_le_div (by positivity : 0 < (2:ℝ)^i)).mpr (dyadicScale_le (by linarith) hi)
  have hX : 1 ≤ 2*(2:ℝ)^j := one_le_mul_of_one_le_of_one_le (by norm_num) (one_le_pow₀ (by norm_num))
  exact ⟨by unfold transposedL; positivity,tr _ _ hX hY⟩

/-- The error of one actual row block after eliminating the maximum over the two
divisor scales. All multiplicities and the secondary loss remain explicit. -/
theorem kummerBlockBound {W H : ℝ → ℂ} {J : Bool → ℝ → ℂ} (summ : SquareWeightSummation k W H J)
    (ht : KummerTameConductor S x B.local) {P K M Ξ R : ℝ} (hP : 1 ≤ P) (hK : 0 ≤ K)
    (hM : 0 < M) (hΞ : 1 ≤ Ξ) (hR : Ξ ≤ R) {g : 𝓘} (hg : Squarefree g) (w : 𝓘 → ℂ)
    (support : ∀ b ∈ shell s₀ P, w b ≠ 0 → IsCoprime g b)
    (profile : ∀ b ∈ shell s₀ P, ∀ c ∈ shell s₀ P, w b ≠ 0 → w c ≠ 0 → ∀ v ∈ S, kummerClass x b v = kummerClass x c v)
    {Ct η α : ℝ} (hCt : 0 ≤ Ct) (hη : 0 ≤ η) (U : RowSieveBounds s₀ β P)
    (hL : ∀ j, U.L j = transposedL Ct η α (2^j) P) (j : ℕ) (i : FixedGcdError) :
    let A := (2:ℝ)^j
    let Q := kummerRowBlock x B π S (zero_lt_one.trans_le hP) hK U j
    let D := kummerRowData x B π S summ (zero_lt_one.trans_le hP) hK U hg hM (zero_lt_one.trans_le hΞ) w j
    let C := 4*Ξ/ErrorBlock.FixedGcdData.lambda (s := s₀)
    let Z := Ct*(4*A*P)^η*(3*(C*(if i.dual then M else P))+2*(C*√(M/A)*(2*A)^α))
    ‖D.arithmeticError i (fun p => kummerIdealCharacter x B π (p.1*p.2))‖ ≤
      (2*Q.C*D.kernelConstant) * (if i.dual then (2:ℝ)^(normalizedFactors s₀).toFinset.card else 1) *
      (idealDivisors (s₀*g)).card * (Nat.size ⌊2*P⌋₊ : ℝ)^2 * Q.T^2 * D.secondaryLoss i R * Q.energy w * Z := by
  intro A Q D C Z
  have hA : 1 ≤ A := one_le_pow₀ (by norm_num)
  have hA₀ := zero_lt_one.trans_le hA
  have hP₀ := zero_lt_one.trans_le hP
  have hC : 0 ≤ C := by dsimp [C,ErrorBlock.FixedGcdData.lambda]; positivity
  have hZ : 0 ≤ Z := by cases i <;> dsimp [Z,FixedGcdError.dual] <;> positivity
  exact kummerFixedGcdEstimate x B π S ht summ Q hA₀ hg hM (zero_lt_one.trans_le hΞ) (hΞ.trans hR) hR hZ
    w support profile i (fun e he u _ v _ h => D.weight_geom_le i he u v hΞ hA hP hCt hη
      (fun l => congrFun (hL j) l) h)

end Masullo.QRH.MeanSquare.General
