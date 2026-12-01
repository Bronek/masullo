import Masullo.QRH.MeanSquare.SieveGcd
import Masullo.QRH.MeanSquare.ReflectionSieve

/-!
# The transposed full-cutoff bound

`(E_α)` puts the exponent on the columns. The fixed-gcd errors need the transposed estimate of
[§5, (13)](../../../docs/gl-sieve/report.md#eq-13). Start from the full-cutoff bound `fullCutoff_of_shellExponent`, restrict
the rows to one class, apply quadratic reciprocity there (`reciprocal_sieve`), transpose, and
recombine the classes.
-/

noncomputable section

open NumberField Ideal Finset

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

theorem SieveBound.congr {ι κ : Type*} {rows : Finset ι} {cols : Finset κ} {H H' : ι → κ → ℂ}
    {B : ℝ} (h : SieveBound rows cols H B) (hH : ∀ a ∈ rows, ∀ b ∈ cols, H a b = H' a b) :
    SieveBound rows cols H' B := fun z =>
  (Finset.sum_congr rfl fun a ha => congrArg (fun t : ℂ => ‖t‖ ^ 2)
    (Finset.sum_congr rfl fun b hb => by rw [hH a ha b hb])).symm.le.trans (h z)

lemma starred_of_mem_sieveIdeals {X : ℝ} (hX : 0 ≤ X) {a : Ideal 𝓔}
    (ha : a ∈ sieveIdeals (span {72}) X) : Starred a := by
  obtain ⟨-, hsq, hcop⟩ := (mem_sieveIdeals hX).mp ha
  exact ⟨⟨hsq.ne_zero, hcop.of_isCoprime_of_dvd_right
    (span_singleton_dvd_span_singleton_iff_dvd.mpr ⟨12, by norm_num⟩)⟩, hsq⟩

/-- Full cutoffs with the exponent `α` on the rows. -/
def TransposedFullCutoff (α : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ X Y : ℝ, 1 ≤ X → 1 ≤ Y →
    SieveBound (sieveIdeals (span {72}) X) (sieveIdeals (span {72}) Y) familyEntry
      (C * (X * Y) ^ η * (Y + X ^ α))

theorem transposedFullCutoff (quad : DeloupTuraevTheorem1) {α : ℝ} (hα : 1 ≤ α)
    (h : ShellExponent α) : TransposedFullCutoff α := by
  classical
  intro η hη
  obtain ⟨C, hC, hb⟩ := fullCutoff_of_shellExponent hα h hη
  refine ⟨Fintype.card QuadraticFamilyClass * C, by positivity, fun X Y hX hY => ?_⟩
  have hX0 : 0 ≤ X := by linarith
  have hY0 : 0 ≤ Y := by linarith
  have hB0 : 0 ≤ C * (Y * X) ^ η * (Y + X ^ α) := by positivity
  have key : SieveBound (sieveIdeals (span {72}) X) (sieveIdeals (span {72}) Y) familyEntry
      ((Finset.univ : Finset QuadraticFamilyClass).card * (C * (Y * X) ^ η * (Y + X ^ α))) :=
    SieveBound.of_col_fibres Finset.univ familyClass (fun _ _ => Finset.mem_univ _) fun g _ => by
      have h1 := ((hb Y X hY hX).restrict (Finset.filter_subset (familyClass · = g) _)
        subset_rfl).congr (H' := primaryQuadraticSymbol) fun k hk n hn =>
          eisensteinQuadraticCharacter_eq_symbol
            (starred_of_mem_sieveIdeals hY0 (Finset.filter_subset _ _ hk)).1
            (starred_of_mem_sieveIdeals hX0 hn).1
      have h2 := ReflectionSieve.reciprocal_sieve quad h1 g
        (fun k hk => ⟨starred_of_mem_sieveIdeals hY0 (Finset.filter_subset _ _ hk),
          (Finset.mem_filter.mp hk).2⟩)
        (fun n hn => starred_of_mem_sieveIdeals hX0 hn)
      exact (h2.transpose hB0).congr fun n hn k hk =>
        (eisensteinQuadraticCharacter_eq_symbol
          (starred_of_mem_sieveIdeals hX0 hn).1
          (starred_of_mem_sieveIdeals hY0 (Finset.filter_subset _ _ hk)).1).symm
  refine key.mono (le_of_eq ?_)
  rw [Finset.card_univ, mul_comm Y X]
  ring

end Masullo.QRH.MeanSquare
