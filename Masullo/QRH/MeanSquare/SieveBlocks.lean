import Masullo.QRH.MeanSquare.SieveGcd
import Masullo.QRH.MeanSquare.SievePairCharacter
import Masullo.QRH.MeanSquare.Divisors

/-!
# Reduced pairs, row blocks and the five errors

In the fixed-gcd sum of [§4, (9)](../../../docs/gl-sieve/report.md#eq-9), for a gcd `g` and class `u`, the reduced
coefficients `w_b = z_{g b}` (`reducedCoeff`) live on the reduced shell `(P, 2P]`,
`P = N / N g`, and a kernel `κ(b, c)` on coprime reduced pairs gives the bilinear form
`pairForm`. The rows with `s(a) ≤ K` split into dyadic blocks `B = 2^i` (`BlockData`). In each
block the dual side (Poisson [(E3)](../../../docs/gl-sieve/examples.md#eq-e3) after Möbius over `e ∣ s g`) and the direct side (the short sum
on `(a, s g) = 1`) expand by [§4, (11)](../../../docs/gl-sieve/report.md#eq-11) and [(E2)](../../../docs/gl-sieve/examples.md#eq-e2) into the two main terms `T, T'` and the five errors
`E₁, …, E₅`, with the cutoffs `Y = V₀/(5S)`, `Z = 2 V₀ S`, `L = 100 S²`, `S = (2MN)^δ`.
`blockKernel = T - T' - E₁ - E₂ + E₃ + E₄ - E₅`.
-/

noncomputable section

open NumberField Ideal Finset
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

/-- `s = (2) λ`, the radical of `72`, `N s = 12`. -/
def sixRad : Ideal 𝓔 := span {(2 : 𝓔)} * lambdaIdeal

open Classical in
/-- The [reduced coefficients before (9)](../../../docs/gl-sieve/report.md#eq-9) have original column index `g b`. -/
def reducedCoeff (N : ℝ) (g : Ideal 𝓔) (u : QuadraticFamilyClass) (z : Ideal 𝓔 → ℂ)
    (b : Ideal 𝓔) : ℂ :=
  if IsCoprime b g ∧ g * b ∈ sieveShell N ∧ familyClass (g * b) = u then z (g * b) else 0

open Classical in
/-- Coprime pairs of the reduced shell `(P, 2P]`. -/
def reducedPairs (P : ℝ) : Finset (Ideal 𝓔 × Ideal 𝓔) :=
  (sieveShell P ×ˢ sieveShell P).filter fun p => IsCoprime p.1 p.2

/-- The bilinear form `Σ_{(b,c)=1} w_b w̄_c κ(b,c)` on the reduced shell `(P, 2P]`. -/
def pairForm (N : ℝ) (g : Ideal 𝓔) (u : QuadraticFamilyClass) (z : Ideal 𝓔 → ℂ)
    (κ : Ideal 𝓔 → Ideal 𝓔 → ℂ) : ℂ :=
  ∑ p ∈ reducedPairs (N / absNorm g),
    reducedCoeff N g u z p.1 * conj (reducedCoeff N g u z p.2) * κ p.1 p.2

section pairForm

variable {N : ℝ} {g : Ideal 𝓔} {u : QuadraticFamilyClass} {z : Ideal 𝓔 → ℂ}

lemma pairForm_add (κ κ' : Ideal 𝓔 → Ideal 𝓔 → ℂ) :
    pairForm N g u z (fun b c => κ b c + κ' b c) = pairForm N g u z κ + pairForm N g u z κ' := by
  simp only [pairForm, mul_add, Finset.sum_add_distrib]

lemma pairForm_sub (κ κ' : Ideal 𝓔 → Ideal 𝓔 → ℂ) :
    pairForm N g u z (fun b c => κ b c - κ' b c) = pairForm N g u z κ - pairForm N g u z κ' := by
  simp only [pairForm, mul_sub, Finset.sum_sub_distrib]

end pairForm

/-- The ideal Möbius function in `ℂ`. -/
def mu (d : Ideal 𝓔) : ℂ := (Masullo.QRH.idealMoebius d : ℂ)

/-- The data of one row block `B = 2^i`. -/
structure BlockData where
  W : 𝓢(ℝ, ℂ)
  M : ℝ
  N : ℝ
  K : ℝ
  δ : ℝ
  g : Ideal 𝓔
  i : ℕ

namespace BlockData

variable (D : BlockData)

def B : ℝ := 2 ^ D.i
def P : ℝ := D.N / absNorm D.g
def S : ℝ := (2 * D.M * D.N) ^ D.δ
def A : ℝ := √(D.M / D.B)
def L : ℝ := 100 * D.S ^ 2

open Classical in
/-- Starred `a₂` with `N a₂ ≤ K` in block `i`: `[1,2]` for `i = 0`, else `(2^i, 2^(i+1)]`. -/
def rows : Finset (Ideal 𝓔) :=
  (sieveIdeals (span {72}) D.K).filter fun a => Nat.size (absNorm a - 1) - 1 = D.i

/-- Dual-side data for a pair `(b, c)`, `e ∣ s g`, `a₁ ∣ s`, `a₂` in the block. -/
def dualCoeff (b c e a₁ a₂ : Ideal 𝓔) : ℂ :=
  D.M * mu e * eisensteinQuadraticCharacter (b * c) e *
    eisensteinQuadraticCharacter (b * c) (a₁ * a₂) /
    (absNorm e * √((absNorm b * absNorm c : ℕ) : ℝ))

def dualV (b c e a₁ a₂ : Ideal 𝓔) : ℝ :=
  √((absNorm e * absNorm b * absNorm c : ℕ) / D.M / absNorm (a₁ * a₂))

def dualV₀ (e : Ideal 𝓔) : ℝ := D.P * √(absNorm e : ℝ) / √(D.B * D.M)

/-- Nonzero ideals of norm at most `L`. -/
def nonzeroUpTo (L : ℝ) : Finset (Ideal 𝓔) := (idealsLe L).erase ⊥

open Classical in
/-- `Σ_{e ∣ s g} Σ_{a₁ ∣ s} Σ_{a₂} κ · Σ_{d ∣ bc, pred} μ(d) · term`. -/
def dualSum (pred : ℝ → ℝ → Prop) (term : ℝ → ℂ) (b c : Ideal 𝓔) : ℂ :=
  ∑ e ∈ idealDivisors (sixRad * D.g), ∑ a₁ ∈ idealDivisors sixRad, ∑ a₂ ∈ D.rows,
    D.dualCoeff b c e a₁ a₂ *
      ∑ d ∈ (idealDivisors (b * c)).filter (fun d => pred (D.dualV₀ e) (absNorm d)),
        mu d * term (D.dualV b c e a₁ a₂ / absNorm d)

def mainDual : Ideal 𝓔 → Ideal 𝓔 → ℂ :=
  D.dualSum (fun _ _ => True) (fun V' => V' * zeroMode (dualWeight D.W))

/-- `E₁`: large divisors, integral term (`Z = 2 V₀ S`). -/
def errOne : Ideal 𝓔 → Ideal 𝓔 → ℂ :=
  D.dualSum (fun V₀ n => 2 * V₀ * D.S < n) (fun V' => V' * zeroMode (dualWeight D.W))

/-- `E₂`: the constant `f(0)/6` for `N d ≤ Z`, sign removed. -/
def errTwo : Ideal 𝓔 → Ideal 𝓔 → ℂ :=
  D.dualSum (fun V₀ n => n ≤ 2 * V₀ * D.S) (fun _ => dualWeight D.W 0 / Nat.card 𝓔ˣ)

/-- `E₃`: middle divisors `Y < N d ≤ Z` (`Y = V₀/(5S)`), transformed sum with `N j ≤ L`. -/
def errThree : Ideal 𝓔 → Ideal 𝓔 → ℂ :=
  D.dualSum (fun V₀ n => V₀ / (5 * D.S) < n ∧ n ≤ 2 * V₀ * D.S)
    (fun V' => V' * ∑ j ∈ nonzeroUpTo D.L, sqTransform (dualWeight D.W) (V' * absNorm j))

open Classical in
/-- Direct side: `Σ_{a₂, (a₂,g)=1} Ψ(a₂) Σ_{d ∣ s g bc, pred} μ(d) · term`, `V = √(M / N a₂)`. -/
def directSum (pred : ℝ → Prop) (term : ℝ → ℂ) (b c : Ideal 𝓔) : ℂ :=
  ∑ a₂ ∈ D.rows.filter (fun a => IsCoprime a D.g),
    eisensteinQuadraticCharacter (b * c) a₂ *
      ∑ d ∈ (idealDivisors (sixRad * D.g * (b * c))).filter (fun d => pred (absNorm d)),
        mu d * term (√(D.M / absNorm a₂) / absNorm d)

def mainDirect : Ideal 𝓔 → Ideal 𝓔 → ℂ :=
  D.directSum (fun _ => True) (fun V' => V' * zeroMode (directWeight D.W))

/-- `E₄`: large divisors on the direct side. -/
def errFour : Ideal 𝓔 → Ideal 𝓔 → ℂ :=
  D.directSum (fun n => 2 * D.A * D.S < n) (fun V' => V' * zeroMode (directWeight D.W))

/-- `E₅`: middle divisors on the direct side, transformed sum with `N j ≤ L`. -/
def errFive : Ideal 𝓔 → Ideal 𝓔 → ℂ :=
  D.directSum (fun n => D.A / (5 * D.S) < n ∧ n ≤ 2 * D.A * D.S)
    (fun V' => V' * ∑ j ∈ nonzeroUpTo D.L, sqTransform (directWeight D.W) (V' * absNorm j))

def err : Fin 5 → Ideal 𝓔 → Ideal 𝓔 → ℂ :=
  ![D.errOne, D.errTwo, D.errThree, D.errFour, D.errFive]

/-- `T - T' - E₁ - E₂ + E₃ + E₄ - E₅`. -/
def blockKernel (b c : Ideal 𝓔) : ℂ :=
  D.mainDual b c - D.mainDirect b c - D.errOne b c - D.errTwo b c + D.errThree b c +
    D.errFour b c - D.errFive b c

end BlockData

/-- The block `B = 2^i` of the local sum `Σ₃(M, N, K, g, ·, ·)`. -/
def block (W : 𝓢(ℝ, ℂ)) (M N K δ : ℝ) (g : Ideal 𝓔) (i : ℕ) : BlockData := ⟨W, M, N, K, δ, g, i⟩

/-- The pair form of a block kernel is the main difference plus the signed five errors. -/
lemma exists_pairForm_blockKernel_eq (N : ℝ) (g : Ideal 𝓔) (u : QuadraticFamilyClass)
    (z : Ideal 𝓔 → ℂ) (D : BlockData) : ∃ r : ℂ,
    pairForm N g u z D.blockKernel =
      pairForm N g u z (fun b c => D.mainDual b c - D.mainDirect b c) + r ∧
      ‖r‖ ≤ ∑ j : Fin 5, ‖pairForm N g u z (D.err j)‖ := by
  refine ⟨-pairForm N g u z D.errOne - pairForm N g u z D.errTwo + pairForm N g u z D.errThree +
    pairForm N g u z D.errFour - pairForm N g u z D.errFive, ?_, ?_⟩
  · unfold pairForm
    rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold BlockData.blockKernel
    ring
  · have e : (D.err 0, D.err 1, D.err 2, D.err 3, D.err 4) =
        (D.errOne, D.errTwo, D.errThree, D.errFour, D.errFive) := rfl
    simp only [Prod.mk.injEq] at e
    rw [Fin.sum_univ_five, e.1, e.2.1, e.2.2.1, e.2.2.2.1, e.2.2.2.2]
    set x₁ := pairForm N g u z D.errOne
    set x₂ := pairForm N g u z D.errTwo
    set x₃ := pairForm N g u z D.errThree
    set x₄ := pairForm N g u z D.errFour
    set x₅ := pairForm N g u z D.errFive
    have h1 := norm_sub_le (-x₁ - x₂ + x₃ + x₄) x₅
    have h2 := norm_add_le (-x₁ - x₂ + x₃) x₄
    have h3 := norm_add_le (-x₁ - x₂) x₃
    have h4 := norm_sub_le (-x₁) x₂
    have h5 := norm_neg x₁
    linarith

/-- Summed over blocks, the main differences stay together inside one norm. -/
lemma norm_sum_pairForm_blockKernel_le (N : ℝ) (g : Ideal 𝓔) (u : QuadraticFamilyClass)
    (z : Ideal 𝓔 → ℂ) (s : Finset ℕ) (D : ℕ → BlockData) :
    ‖∑ i ∈ s, pairForm N g u z (D i).blockKernel‖ ≤
      ‖∑ i ∈ s, pairForm N g u z (fun b c => (D i).mainDual b c - (D i).mainDirect b c)‖ +
        ∑ i ∈ s, ∑ j : Fin 5, ‖pairForm N g u z ((D i).err j)‖ := by
  have h := fun i => exists_pairForm_blockKernel_eq N g u z (D i)
  let r : ℕ → ℂ := fun i => (h i).choose
  have hsum : ∑ i ∈ s, pairForm N g u z (D i).blockKernel =
      ∑ i ∈ s, (pairForm N g u z (fun b c => (D i).mainDual b c - (D i).mainDirect b c) + r i) :=
    Finset.sum_congr rfl fun i _ => (h i).choose_spec.1
  rw [hsum, Finset.sum_add_distrib]
  refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => (h i).choose_spec.2)

/-- A bound function for the full-cutoff matrices `𝓛(X, Y)` (rows first). -/
def IsCutoffBound (Lb : ℝ → ℝ → ℝ) : Prop :=
  ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y → 0 ≤ Lb X Y ∧
    SieveBound (sieveIdeals (span {72}) X) (sieveIdeals (span {72}) Y) familyEntry (Lb X Y)

/-- The factor `m_i` in the minimum of [§4, (12)](../../../docs/gl-sieve/report.md#eq-12). -/
def errWeight (j : Fin 5) (M P : ℝ) : ℝ := if j.val < 3 then M / P else 1

end Masullo.QRH.MeanSquare
