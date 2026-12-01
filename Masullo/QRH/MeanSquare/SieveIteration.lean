import Masullo.QRH.MeanSquare.General.Iteration
import Masullo.QRH.MeanSquare.Family

/-!
# The Goldmakher–Louvel iteration for the Eisenstein family

The bound `EisensteinGoldmakherLouvel` is reduced to three estimates on starred dyadic shells:
the initial estimate `(E₂)` (`ShellExponent 2`), Theorem 4.3 of Goldmakher–Louvel under `(E_α)`
(`TheoremFourThreeStep`), and the row enlargement of Heath-Brown's Lemma 9
(`RowEnlargement`). Together they give `(E_{2-1/α})` from `(E_α)`, hence every `(E_α)` with
`α > 1`, and the full-cutoff bound follows by a dyadic decomposition of both indices.
References are to L. Goldmakher and B. Louvel, *A quadratic large sieve inequality over number
fields*, arXiv:1112.1642v2, §4, and to D. R. Heath-Brown, *A mean value estimate for real
character sums*, Acta Arith. 72 (1995), §3, Lemma 9.
-/

noncomputable section

open NumberField Ideal

namespace Masullo.QRH.MeanSquare

/-! ### The family on dyadic shells -/

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

/-- The entry of the Eisenstein family's matrix at row `a` and column `b`. -/
def familyEntry (a b : Ideal 𝓔) : ℂ := eisensteinQuadraticCharacter b a

/-- The starred shell `X < N(a) ≤ 2X` for `c = (72)`, as in Goldmakher–Louvel, §4. -/
def sieveShell (X : ℝ) : Finset (Ideal 𝓔) :=
  open Classical in
  (sieveIdeals (span {72}) (2 * X)).filter fun a => X < (absNorm a : ℝ)

lemma mem_sieveIdeals {c : Ideal 𝓔} {X : ℝ} (hX : 0 ≤ X) {a : Ideal 𝓔} :
    a ∈ sieveIdeals c X ↔ (absNorm a : ℝ) ≤ X ∧ Squarefree a ∧ IsCoprime a c := by
  simp only [sieveIdeals, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    Nat.le_floor_iff hX]

lemma sieveIdeals_subset_idealsLe {c : Ideal 𝓔} {X : ℝ} : sieveIdeals c X ⊆ idealsLe X := by
  intro a ha
  simp only [sieveIdeals, Finset.mem_filter] at ha
  simpa only [idealsLe] using ha.1

lemma norm_quadraticIdealCharacter_le {n : Ideal 𝓔} (hn : AwayFromSix n) (a : Ideal 𝓔) :
    ‖quadraticIdealCharacter hn a‖ ≤ 1 := by
  by_cases h : a ≠ 0 ∧ IsCoprime a (quadraticConductor n)
  · have hsq : ‖quadraticIdealCharacter hn a‖ ^ 2 = 1 := by
      rw [← norm_pow, quadraticIdealCharacter_sq hn h.1 h.2, norm_one]
    nlinarith [norm_nonneg (quadraticIdealCharacter hn a)]
  · have h0 : quadraticIdealCharacter hn a = 0 := by
      by_contra h0
      exact h (((quadraticIdealCharacter_isRay hn).2.1 a).mp h0)
    simp [h0]

lemma norm_familyEntry_le (a b : Ideal 𝓔) : ‖familyEntry a b‖ ≤ 1 := by
  unfold familyEntry eisensteinQuadraticCharacter
  split_ifs <;> exact norm_quadraticIdealCharacter_le _ _

/-- Estimate `(E_α)` of Goldmakher–Louvel, §4, for the Eisenstein family on starred dyadic
shells, with the loss `(MN)^η` for every `η > 0`. -/
def ShellExponent (α : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
    SieveBound (sieveShell M) (sieveShell N) familyEntry (C * (M * N) ^ η * (M + N ^ α))

theorem ShellExponent.mono {α β : ℝ} (hαβ : α ≤ β) (h : ShellExponent α) : ShellExponent β := by
  intro η hη
  obtain ⟨C, hC, hb⟩ := h η hη
  refine ⟨C, hC, fun M N hM hN => (hb M N hM hN).mono ?_⟩
  gcongr

/-- Dyadic subdivision as in the proof of [§5, (13)](../../../docs/gl-sieve/report.md#eq-13) takes `(E_α)` on dyadic shells to the bound
on the full cut-offs `N(a) ≤ M`, `N(b) ≤ N`, with a larger loss `(MN)^η`. -/
theorem fullCutoff_of_shellExponent {α : ℝ} (hα : 1 ≤ α) (h : ShellExponent α) {η : ℝ}
    (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
      SieveBound (sieveIdeals (span {72}) M) (sieveIdeals (span {72}) N) familyEntry
        (C * (M * N) ^ η * (M + N ^ α)) :=
  General.fullCutoff_of_shellExponent (s := span {72}) norm_familyEntry_le hα h hη

/-- Goldmakher–Louvel, Theorem 4.3, for the Eisenstein family on starred dyadic shells:
`B(M, N) ≪_ε (MN)^ε (M + N + N^(2α-1) M^(1-α))`. -/
def TheoremFourThree (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
    SieveBound (sieveShell M) (sieveShell N) familyEntry
      (C * (M * N) ^ ε * (M + N + N ^ (2 * α - 1) * M ^ (1 - α)))

/-- Goldmakher–Louvel, Theorem 4.3: `(E_α)` implies the bound of `TheoremFourThree α`.
Here it is required only for `1 < α ≤ 2`. This is a proof obligation, not a cited result. -/
def TheoremFourThreeStep : Prop :=
  ∀ α : ℝ, 1 < α → α ≤ 2 → ShellExponent α → TheoremFourThree α

/-- Row enlargement, after Heath-Brown, Lemma 9, and Goldmakher–Louvel, §4: for
`T ≥ max(1, C log(2XN))`, a bound for the rows of norm in `(TX, 2TX]` gives a fixed multiple
of it for the rows of norm in `(X, 2X]`. This is a proof obligation, not a cited result. -/
def RowEnlargement : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ X N T B : ℝ, 1 ≤ X → 1 ≤ N → 1 ≤ T →
    C * Real.log (2 * X * N) ≤ T → 0 ≤ B →
    SieveBound (sieveShell (T * X)) (sieveShell N) familyEntry B →
    SieveBound (sieveShell X) (sieveShell N) familyEntry (c * B)

/-- Goldmakher–Louvel, §4, deduction of `(E_{2-1/α})` from Theorem 4.3 at `α`: with
`T = N^(2-1/α)`, either `T ≪ M log(2MN)` and the last term of Theorem 4.3 is `O(M log² 2MN)`,
or row enlargement compares the rows at `M` with the rows at `T`. -/
theorem shellExponent_step {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) (h43 : TheoremFourThree α)
    (hrow : RowEnlargement) : ShellExponent (2 - 1 / α) :=
  General.shellExponent_step (s := span {72}) (H := familyEntry) hα hα2 h43 hrow

/-- Goldmakher–Louvel, §4: from `(E₂)` and the step `(E_α) ⇒ (E_{2-1/α})` on `(1, 2]`, the
estimates `(E_{1+1/(j+1)})` hold for every `j`, hence `(E_α)` for every `α > 1`. -/
theorem shellExponent_of_iteration (h2 : ShellExponent 2)
    (hstep : ∀ α : ℝ, 1 < α → α ≤ 2 → ShellExponent α → ShellExponent (2 - 1 / α))
    {α : ℝ} (hα : 1 < α) : ShellExponent α :=
  General.shellExponent_of_iteration (s := span {72}) (H := familyEntry) h2 hstep hα

/-- Every `(E_α)` with `α > 1` gives the full-cutoff bound `EisensteinGoldmakherLouvel`. -/
theorem eisensteinGoldmakherLouvel_of_shellExponent
    (h : ∀ α : ℝ, 1 < α → ShellExponent α) : EisensteinGoldmakherLouvel :=
  fun _ => General.sieve_of_shellExponent (s := span {72}) norm_familyEntry_le h

/-- `EisensteinGoldmakherLouvel` from the three obligations of the Goldmakher–Louvel
argument: the initial estimate `(E₂)`, Theorem 4.3, and row enlargement. -/
theorem eisensteinGoldmakherLouvel_of_obligations (h2 : ShellExponent 2)
    (h43 : TheoremFourThreeStep) (hrow : RowEnlargement) : EisensteinGoldmakherLouvel :=
  eisensteinGoldmakherLouvel_of_shellExponent fun _ hα =>
    shellExponent_of_iteration h2
      (fun α h1 h2' hE => shellExponent_step h1 h2' (h43 α h1 h2' hE) hrow) hα

end Masullo.QRH.MeanSquare
