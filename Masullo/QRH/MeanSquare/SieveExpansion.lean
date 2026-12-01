import Masullo.QRH.MeanSquare.SieveLocalReduce

/-!
# Expansion of the fixed-gcd sum

In [§4, (9)](../../../docs/gl-sieve/report.md#eq-9), `localSum_eq_pairForm` writes `Σ₃` as the pair form of the complete minus the short row sum.
On each supported reduced pair the complete sum expands into the dual terms `T - E₁ - E₂ + E₃`
(`DualExpansion`) and the short sum into the direct terms `T' - E₄ + E₅` (`DirectExpansion`),
each up to `O(R⁻¹)` with `R = 2MN`. Summing a remainder of size `ε` over the pairs costs
`ε · #shell · Z²` (`norm_pairForm_le_of_bound`), and `#shell ≪ R`.
-/

noncomputable section

open NumberField Ideal Finset
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

/-- The hypotheses on a reduced pair `(b, c)` supported by the [reduced coefficients before (9)](../../../docs/gl-sieve/report.md#eq-9). -/
structure SupportedPair (N : ℝ) (g b c : Ideal 𝓔) : Prop where
  pair : IsReducedPair b c
  starred : Starred g
  left : IsCoprime b g
  right : IsCoprime c g
  memLeft : b ∈ sieveShell (N / absNorm g)
  memRight : c ∈ sieveShell (N / absNorm g)

/-- The narrower upper cut-off of GL Proposition 5.2, described at [§4, (10)](../../../docs/gl-sieve/report.md#eq-10), with `1 ≤ M, N, K`. -/
def InWindow (ν M N K : ℝ) : Prop :=
  1 ≤ M ∧ 1 ≤ N ∧ 1 ≤ K ∧ N ^ 2 / M * (M * N) ^ ν ≤ K ∧ K ≤ M * (M * N) ^ (-ν)

/-- Dual terms in [§4, (9)](../../../docs/gl-sieve/report.md#eq-9). On this side the complete row sum is `Σ_B (T - E₁ - E₂ + E₃)` up to `O(R⁻¹)`. -/
def DualExpansion (W : 𝓢(ℝ, ℂ)) : Prop :=
  ∀ δ ν : ℝ, 0 < δ → δ < 1 / 10 → 0 < ν → ∃ C ≥ (0 : ℝ), ∀ M N K : ℝ, InWindow ν M N K →
    ∀ g b c : Ideal 𝓔, 1 ≤ N / absNorm g → SupportedPair N g b c →
      ‖completeRowSum W M g b c - ∑ i ∈ range (Nat.size ⌊K⌋₊),
          ((block W M N K δ g i).mainDual b c - (block W M N K δ g i).errOne b c -
            (block W M N K δ g i).errTwo b c + (block W M N K δ g i).errThree b c)‖ ≤
        C / (2 * M * N)

/-- Direct terms in [§4, (11)](../../../docs/gl-sieve/report.md#eq-11). On this side the short row sum is `Σ_B (T' - E₄ + E₅)` up to `O(R⁻¹)`. -/
def DirectExpansion (W : 𝓢(ℝ, ℂ)) : Prop :=
  ∀ δ ν : ℝ, 0 < δ → δ < 1 / 10 → 0 < ν → ∃ C ≥ (0 : ℝ), ∀ M N K : ℝ, InWindow ν M N K →
    ∀ g b c : Ideal 𝓔, 1 ≤ N / absNorm g → SupportedPair N g b c →
      ‖shortRowSum W M K g b c - ∑ i ∈ range (Nat.size ⌊K⌋₊),
          ((block W M N K δ g i).mainDirect b c - (block W M N K δ g i).errFour b c +
            (block W M N K δ g i).errFive b c)‖ ≤
        C / (2 * M * N)

section

variable {N : ℝ} {g : Ideal 𝓔} {u : QuadraticFamilyClass} {z : Ideal 𝓔 → ℂ}

/-- A kernel bounded by `ε` on supported pairs has pair form at most `ε · #shell · Z²`. -/
theorem norm_pairForm_le_of_bound {κ : Ideal 𝓔 → Ideal 𝓔 → ℂ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ b c, SupportedPair N g b c → ‖κ b c‖ ≤ ε) :
    ‖pairForm N g u z κ‖ ≤ ε * (sieveShell (N / absNorm g)).card * localNormSq N g u z := by
  classical
  set S := sieveShell (N / absNorm g)
  set w := reducedCoeff N g u z
  have hterm : ∀ p ∈ reducedPairs (N / absNorm g),
      ‖w p.1 * conj (w p.2) * κ p.1 p.2‖ ≤ ε * (‖w p.1‖ * ‖w p.2‖) := by
    intro p hp
    obtain ⟨hpS, hcop⟩ := Finset.mem_filter.mp hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hpS
    rw [norm_mul, norm_mul, RCLike.norm_conj]
    by_cases hb : w p.1 = 0
    · simp [hb]
    by_cases hc : w p.2 = 0
    · simp [hc]
    obtain ⟨hpair, hg, hbg, hcg⟩ := isReducedPair_of_reducedCoeff hb hc hcop
    have := h p.1 p.2 ⟨hpair, hg, hbg, hcg, h1, h2⟩
    nlinarith [mul_nonneg (norm_nonneg (w p.1)) (norm_nonneg (w p.2))]
  have hsub : reducedPairs (N / absNorm g) ⊆ S ×ˢ S := Finset.filter_subset _ _
  calc ‖pairForm N g u z κ‖
      ≤ ∑ p ∈ reducedPairs (N / absNorm g), ε * (‖w p.1‖ * ‖w p.2‖) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
    _ ≤ ∑ p ∈ S ×ˢ S, ε * (‖w p.1‖ * ‖w p.2‖) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    _ = ε * (∑ b ∈ S, ‖w b‖) ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_product, sq, Finset.sum_mul_sum]
    _ ≤ ε * (S.card * ∑ b ∈ S, ‖w b‖ ^ 2) := by
        gcongr
        exact sq_sum_le_card_mul_sum_sq
    _ ≤ ε * S.card * localNormSq N g u z := by
        rw [← mul_assoc]
        gcongr
        exact sum_reducedCoeff_sq_le N g u z

end

/-- The explicit formula from its dual and direct halves. -/
theorem explicitFormula_of_expansions {W : 𝓢(ℝ, ℂ)} (hdual : DualExpansion W)
    (hdirect : DirectExpansion W) : ExplicitFormula W := by
  classical
  intro δ ν hδ hδ' hν
  obtain ⟨C₁, hC₁, h₁⟩ := hdual δ ν hδ hδ' hν
  obtain ⟨C₂, hC₂, h₂⟩ := hdirect δ ν hδ hδ' hν
  obtain ⟨K₀, hK₀⟩ := exists_card_idealsLe_le
  refine ⟨(C₁ + C₂) * max K₀ 0, by positivity, ?_⟩
  intro M N K hM hN hK hlow hup g u z hP
  have hwin : InWindow ν M N K := ⟨hM, hN, hK, hlow, hup⟩
  set P := N / absNorm g
  set R := 2 * M * N
  have hR : 0 < R := by positivity
  have hrem : ∀ b c, SupportedPair N g b c →
      ‖completeRowSum W M g b c - shortRowSum W M K g b c -
          ∑ i ∈ range (Nat.size ⌊K⌋₊), (block W M N K δ g i).blockKernel b c‖ ≤ (C₁ + C₂) / R := by
    intro b c hbc
    have e : completeRowSum W M g b c - shortRowSum W M K g b c -
        ∑ i ∈ range (Nat.size ⌊K⌋₊), (block W M N K δ g i).blockKernel b c =
        (completeRowSum W M g b c - ∑ i ∈ range (Nat.size ⌊K⌋₊),
          ((block W M N K δ g i).mainDual b c - (block W M N K δ g i).errOne b c -
            (block W M N K δ g i).errTwo b c + (block W M N K δ g i).errThree b c)) -
        (shortRowSum W M K g b c - ∑ i ∈ range (Nat.size ⌊K⌋₊),
          ((block W M N K δ g i).mainDirect b c - (block W M N K δ g i).errFour b c +
            (block W M N K δ g i).errFive b c)) := by
      simp only [BlockData.blockKernel, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      ring
    rw [e, add_div]
    exact (norm_sub_le _ _).trans (add_le_add (h₁ M N K hwin g b c hP hbc)
      (h₂ M N K hwin g b c hP hbc))
  have hform : localSum W M N K g u z - ∑ i ∈ range (Nat.size ⌊K⌋₊),
      pairForm N g u z (block W M N K δ g i).blockKernel =
      pairForm N g u z (fun b c => completeRowSum W M g b c - shortRowSum W M K g b c -
        ∑ i ∈ range (Nat.size ⌊K⌋₊), (block W M N K δ g i).blockKernel b c) := by
    rw [localSum_eq_pairForm, ← pairForm_sum]
    simp only [pairForm, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have hcard : ((sieveShell P).card : ℝ) ≤ max K₀ 0 * R := by
    have hP1 : 1 ≤ 2 * P := by linarith
    have h1 : ((sieveShell P).card : ℝ) ≤ ((idealsLe (2 * P)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card
        ((Finset.filter_subset _ _).trans sieveIdeals_subset_idealsLe)
    have hPN : P ≤ N := div_le_self (by linarith) (by
      rcases Nat.eq_zero_or_pos (absNorm g) with h0 | h0
      · simp [P, h0] at hP; linarith
      · exact_mod_cast h0)
    calc ((sieveShell P).card : ℝ) ≤ K₀ * (2 * P) := h1.trans (hK₀ _ hP1)
      _ ≤ max K₀ 0 * (2 * P) := by gcongr; exact le_max_left _ _
      _ ≤ max K₀ 0 * R := by gcongr; nlinarith
  have hZ : 0 ≤ localNormSq N g u z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hform]
  refine (norm_pairForm_le_of_bound (by positivity) hrem).trans ?_
  calc (C₁ + C₂) / R * (sieveShell P).card * localNormSq N g u z
      ≤ (C₁ + C₂) / R * (max K₀ 0 * R) * localNormSq N g u z := by gcongr
    _ = (C₁ + C₂) * max K₀ 0 * localNormSq N g u z := by field_simp

end Masullo.QRH.MeanSquare
