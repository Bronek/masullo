import Masullo.QRH.MeanSquare.SieveBlocks
import Masullo.QRH.MeanSquare.SieveEdgeCases
import Masullo.QRH.MeanSquare.SieveTheoremFourThree
import Masullo.QRH.MeanSquare.SieveTransposed

/-!
# Assembly of the local fixed-gcd estimate (16)

`gl-note/repair/lemma72-corrected.md`, §5. The estimate (16) (`LocalGcdEstimate`) follows from
five inputs, stated here as propositions:

* `ExplicitFormula`: §3, `Σ₃ = Σ_B (T - T' - E₁ - E₂ + E₃ + E₄ - E₅) + O(Z²)` in the window (8);
* `ErrorBound`: (12), the five errors summed over the blocks;
* `MainBound`: (15), the main differences summed over the blocks, for any full-cutoff bound;
* `DiagonalBound`: the case `P < 1`, where only `b = c = g` occurs;
* `CompleteBound`: the case `K < 1`, where the complete row sum is bounded by (5).

Stage F (`transposedFullCutoff`) supplies the full-cutoff bound for `MainBound`.
-/

noncomputable section

open NumberField Ideal Finset
open scoped SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

/-- §3: the explicit formula in the window (8), with remainder `O(Z²)`. -/
def ExplicitFormula (W : 𝓢(ℝ, ℂ)) : Prop :=
  ∀ δ ν : ℝ, 0 < δ → δ < 1 / 10 → 0 < ν → ∃ C ≥ (0 : ℝ), ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N → 1 ≤ K →
    N ^ 2 / M * (M * N) ^ ν ≤ K → K ≤ M * (M * N) ^ (-ν) →
    ∀ (g : Ideal 𝓔) (u : QuadraticFamilyClass) (z : Ideal 𝓔 → ℂ), 1 ≤ N / absNorm g →
      ‖localSum W M N K g u z - ∑ i ∈ range (Nat.size ⌊K⌋₊),
          pairForm N g u z (block W M N K δ g i).blockKernel‖ ≤ C * localNormSq N g u z

/-- (12): the five errors summed over the blocks. -/
def ErrorBound (α : ℝ) (W : 𝓢(ℝ, ℂ)) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ δ : ℝ, 0 < δ ∧ δ < 1 / 10 ∧ ∃ C ≥ (0 : ℝ), ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N →
    1 ≤ K → K ≤ M → ∀ (g : Ideal 𝓔) (u : QuadraticFamilyClass) (z : Ideal 𝓔 → ℂ),
      1 ≤ N / absNorm g →
      ∑ i ∈ range (Nat.size ⌊K⌋₊), ∑ j : Fin 5,
          ‖pairForm N g u z ((block W M N K δ g i).err j)‖ ≤
        C * (2 * M * N) ^ ρ * localNormSq N g u z * (M + N / absNorm g + √M * K ^ (α - 1 / 2))

/-- (13)–(15): the main differences summed over the blocks. -/
def MainBound (W : 𝓢(ℝ, ℂ)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C ≥ (0 : ℝ), ∀ Lb : ℝ → ℝ → ℝ, IsCutoffBound Lb →
    ∀ M N K δ : ℝ, 1 ≤ M → 1 ≤ N → 1 ≤ K → K ≤ M →
    ∀ (g : Ideal 𝓔) (u : QuadraticFamilyClass) (z : Ideal 𝓔 → ℂ), 1 ≤ N / absNorm g →
      ‖∑ i ∈ range (Nat.size ⌊K⌋₊), pairForm N g u z (fun b c =>
          (block W M N K δ g i).mainDual b c - (block W M N K δ g i).mainDirect b c)‖ ≤
        C * (2 * M * N) ^ η * localNormSq N g u z * √(M / K) * Lb K (2 * (N / absNorm g))

/-- The case `P < 1`. -/
def DiagonalBound (W : 𝓢(ℝ, ℂ)) : Prop :=
  ∃ C ≥ (0 : ℝ), ∀ M N K : ℝ, 1 ≤ M → ∀ (g : Ideal 𝓔) (u : QuadraticFamilyClass)
    (z : Ideal 𝓔 → ℂ), N / absNorm g < 1 → ‖localSum W M N K g u z‖ ≤ C * M * localNormSq N g u z

/-- The case `K < 1` with `P ≥ 1`. -/
def CompleteBound (W : 𝓢(ℝ, ℂ)) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C ≥ (0 : ℝ), ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N → K < 1 →
    ∀ (g : Ideal 𝓔) (u : QuadraticFamilyClass) (z : Ideal 𝓔 → ℂ), 1 ≤ N / absNorm g →
      ‖localSum W M N K g u z‖ ≤ C * (2 * M * N) ^ η * localNormSq N g u z * (N / absNorm g) ^ 2

lemma sqrt_div_mul_rpow {M K α : ℝ} (hK : 0 < K) :
    √(M / K) * K ^ α = √M * K ^ (α - 1 / 2) := by
  rw [Real.sqrt_div' _ hK.le, Real.rpow_sub hK, Real.sqrt_eq_rpow K]
  ring

/-- (16) from its five inputs. -/
theorem localGcdEstimate_of_pieces (quad : DeloupTuraevTheorem1) {α : ℝ} (hα : 1 ≤ α)
    (hE : ShellExponent α) {W : 𝓢(ℝ, ℂ)} (hsub : ExplicitFormula W) (herr : ErrorBound α W)
    (hmain : MainBound W) (hlt : DiagonalBound W) (hK : CompleteBound W) :
    LocalGcdEstimate α W := by
  intro ν ρ hν hρ
  obtain ⟨C₁, hC₁, h₁⟩ := hlt
  obtain ⟨C₂, hC₂, h₂⟩ := hK ρ hρ
  obtain ⟨δ, hδ, hδ', C₃, hC₃, h₃⟩ := herr (ρ / 2) (by positivity)
  obtain ⟨C₄, hC₄, h₄⟩ := hsub δ ν hδ hδ' hν
  obtain ⟨Ct, hCt, ht⟩ := transposedFullCutoff quad hα hE (ρ / 2) (by positivity)
  set Lb : ℝ → ℝ → ℝ := fun X Y => Ct * (X * Y) ^ (ρ / 2) * (Y + X ^ α) with hLbdef
  have hLb : IsCutoffBound Lb := fun X Y hX hY =>
    ⟨by have : 0 ≤ X := by linarith
        have : 0 ≤ Y := by linarith
        positivity, ht X Y hX hY⟩
  obtain ⟨C₅, hC₅, h₅⟩ := hmain (ρ / 2) (by positivity)
  refine ⟨C₁ + C₂ + C₃ + C₄ + 2 * C₅ * Ct, by positivity,
    fun M N K hM hN hK0 hlow hup g u z => ?_⟩
  set R := 2 * M * N with hRdef
  have hR1 : 1 ≤ R := by nlinarith
  have hR0 : 0 < R := by linarith
  have hRρ : 1 ≤ R ^ ρ := Real.one_le_rpow hR1 hρ.le
  set Z := localNormSq N g u z
  have hZ : 0 ≤ Z := localNormSq_nonneg N g u z
  set P := N / absNorm g with hPdef
  have hP0 : 0 ≤ P := div_nonneg (by linarith) (Nat.cast_nonneg _)
  set Bk := M + P + √M * K ^ (α - 1 / 2) + P * √(M / K) with hBkdef
  have hBk1 : 0 ≤ √M * K ^ (α - 1 / 2) := by positivity
  have hBk2 : 0 ≤ P * √(M / K) := by positivity
  have hMBk : M ≤ Bk := by linarith
  have hBk0 : 0 ≤ Bk := by linarith
  have htot : ∀ c : ℝ, c ≤ C₁ + C₂ + C₃ + C₄ + 2 * C₅ * Ct →
      c * R ^ ρ * Z * Bk ≤ (C₁ + C₂ + C₃ + C₄ + 2 * C₅ * Ct) * R ^ ρ * Z * Bk := fun c hc => by
    gcongr
  have hMN1 : 1 ≤ M * N := by nlinarith
  rcases lt_or_ge P 1 with hP | hP
  · refine (h₁ M N K hM g u z hP).trans ?_
    refine le_trans ?_ (htot C₁ (by nlinarith))
    calc C₁ * M * Z = C₁ * 1 * Z * M := by ring
      _ ≤ C₁ * R ^ ρ * Z * Bk := by gcongr
  have hg : (1 : ℝ) ≤ absNorm g := by
    rcases Nat.eq_zero_or_pos (absNorm g) with h | h
    · rw [hPdef, h, Nat.cast_zero, div_zero] at hP; linarith
    · exact_mod_cast h
  have hPN : P ≤ N := div_le_self (by linarith) hg
  rcases lt_or_ge K 1 with hK1 | hK1
  · refine (h₂ M N K hM hN hK1 g u z hP).trans ?_
    refine le_trans ?_ (htot C₂ (by nlinarith))
    have hν1 : 1 ≤ (M * N) ^ ν := Real.one_le_rpow hMN1 hν.le
    have hN2 : N ^ 2 ≤ M := by
      have h1 : N ^ 2 / M < 1 := lt_of_le_of_lt (le_mul_of_one_le_right
        (by positivity) hν1) (hlow.trans_lt hK1)
      rw [div_lt_one (by linarith)] at h1
      exact h1.le
    have hP2 : P ^ 2 ≤ Bk := by nlinarith
    gcongr
  have hKM : K ≤ M := hup.trans (mul_le_of_le_one_right (by linarith)
    (Real.rpow_le_one_of_one_le_of_nonpos hMN1 (by linarith)))
  have hK0' : 0 < K := by linarith
  set S := ∑ i ∈ range (Nat.size ⌊K⌋₊), pairForm N g u z (block W M N K δ g i).blockKernel
  have hS := norm_sum_pairForm_blockKernel_le N g u z (range (Nat.size ⌊K⌋₊))
    (block W M N K δ g)
  have hsub' := h₄ M N K hM hN hK1 hlow hup g u z hP
  have herr' := h₃ M N K hM hN hK1 hKM g u z hP
  have hmain' := h₅ Lb hLb M N K δ hM hN hK1 hKM g u z hP
  have hρ2 : R ^ (ρ / 2) * R ^ (ρ / 2) = R ^ ρ := by
    rw [← Real.rpow_add hR0]; ring_nf
  have hρ2' : R ^ (ρ / 2) ≤ R ^ ρ := Real.rpow_le_rpow_of_exponent_le hR1 (by linarith)
  have hKP : (K * (2 * P)) ^ (ρ / 2) ≤ R ^ (ρ / 2) := by
    gcongr
    calc K * (2 * P) ≤ M * (2 * N) := by gcongr
      _ = R := by ring
  have hLbK : √(M / K) * Lb K (2 * P) ≤ Ct * R ^ (ρ / 2) * (2 * Bk) := by
    have e : √(M / K) * Lb K (2 * P) =
        Ct * (K * (2 * P)) ^ (ρ / 2) * (2 * (P * √(M / K)) + √M * K ^ (α - 1 / 2)) := by
      rw [hLbdef, ← sqrt_div_mul_rpow hK0']
      ring
    rw [e]
    have : 2 * (P * √(M / K)) + √M * K ^ (α - 1 / 2) ≤ 2 * Bk := by linarith
    gcongr
  have hm : ‖∑ i ∈ range (Nat.size ⌊K⌋₊), pairForm N g u z (fun b c =>
      (block W M N K δ g i).mainDual b c - (block W M N K δ g i).mainDirect b c)‖ ≤
      2 * C₅ * Ct * R ^ ρ * Z * Bk := by
    refine hmain'.trans ?_
    calc C₅ * R ^ (ρ / 2) * Z * √(M / K) * Lb K (2 * P)
        = C₅ * R ^ (ρ / 2) * Z * (√(M / K) * Lb K (2 * P)) := by ring
      _ ≤ C₅ * R ^ (ρ / 2) * Z * (Ct * R ^ (ρ / 2) * (2 * Bk)) := by gcongr
      _ = 2 * C₅ * Ct * (R ^ (ρ / 2) * R ^ (ρ / 2)) * Z * Bk := by ring
      _ = 2 * C₅ * Ct * R ^ ρ * Z * Bk := by rw [hρ2]
  have he : ∑ i ∈ range (Nat.size ⌊K⌋₊), ∑ j : Fin 5,
      ‖pairForm N g u z ((block W M N K δ g i).err j)‖ ≤ C₃ * R ^ ρ * Z * Bk := by
    refine herr'.trans ?_
    have : M + P + √M * K ^ (α - 1 / 2) ≤ Bk := by linarith
    gcongr
  have hs : C₄ * Z ≤ C₄ * R ^ ρ * Z * Bk := by
    calc C₄ * Z = C₄ * 1 * Z * 1 := by ring
      _ ≤ C₄ * R ^ ρ * Z * Bk := by gcongr; linarith
  have htri : ‖localSum W M N K g u z‖ ≤ ‖localSum W M N K g u z - S‖ + ‖S‖ := by
    have h := norm_add_le (localSum W M N K g u z - S) S
    rwa [sub_add_cancel] at h
  have h1 := hsub'.trans hs
  have h2 := hS.trans (add_le_add hm he)
  have h3 := htot (C₃ + C₄ + 2 * C₅ * Ct) (by linarith)
  have e : C₄ * R ^ ρ * Z * Bk + (2 * C₅ * Ct * R ^ ρ * Z * Bk + C₃ * R ^ ρ * Z * Bk) =
      (C₃ + C₄ + 2 * C₅ * Ct) * R ^ ρ * Z * Bk := by ring
  linarith

/-- (16) for a sieve weight from the three remaining inputs; `SieveEdgeCases` settles the two
edge cases. -/
theorem localGcdEstimate_of_main (quad : DeloupTuraevTheorem1) {α : ℝ} (hα : 1 ≤ α)
    (hE : ShellExponent α) {W : 𝓢(ℝ, ℂ)} (hW : IsSieveWeight W) (hsub : ExplicitFormula W)
    (herr : ErrorBound α W) (hmain : MainBound W) : LocalGcdEstimate α W :=
  localGcdEstimate_of_pieces quad hα hE hsub herr hmain (norm_localSum_le_of_lt_one hW)
    fun _ hη => norm_localSum_le_of_K_lt_one hW hη

end Masullo.QRH.MeanSquare
