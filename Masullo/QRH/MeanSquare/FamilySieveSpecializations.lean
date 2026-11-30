import Masullo.QRH.MeanSquare.FamilySieveTransfer
import Masullo.QRH.MeanSquare.RationalDeletion
import Masullo.QRH.MeanSquare.SieveFinal

/-! # Comparison inputs over the Eisenstein field and the rationals -/

open NumberField Ideal Finset

namespace Masullo.QRH.MeanSquare

open Comparison
local notation "E" => CyclotomicField 3 ℚ

/-- The Eisenstein sieve at (72) supplies the comparison for every nonzero target modulus. -/
theorem eisensteinFamilySieve (quad : DeloupTuraevTheorem1)
    (tame : SquarefreeConductorQuotients E) (eval : UnramifiedTwistEvaluation E)
    {χ : Ideal (𝓞 E) → Ideal (𝓞 E) →*₀ ℂ} {f : Ideal (𝓞 E) → Ideal (𝓞 E)}
    {c : Ideal (𝓞 E)} (hc : c ≠ 0) (h : IsQuadraticHeckeFamily c χ f) : FamilySieve c χ :=
  familySieve_acrossModuli tame eval hc (span_singleton_eq_bot.not.mpr (by norm_num)) h
    (eisensteinQuadraticHeckeFamily quad)
    (eisensteinGoldmakherLouvel_of_deloupTuraev quad (eisensteinQuadraticHeckeFamily quad))

namespace Rational

/-- Positive odd squarefree integers at most N. -/
def oddSquarefrees (N : ℕ) : Finset ℕ := (Ioc 0 N).filter fun n => Odd n ∧ Squarefree n

/-- D. R. Heath-Brown, *A mean value estimate for real character sums*,
Acta Arithmetica 72 (1995), Theorem 1, p. 237. The numerator of the Jacobi symbol
is the column and the denominator is the row. -/
def HeathBrownTheorem1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ M N : ℕ, 1 ≤ M → 1 ≤ N →
    SieveBound (oddSquarefrees M) (oddSquarefrees N) (fun m n => (jacobiSym n m : ℤ))
      (C * ((M : ℝ)*N)^ε * (M+N))

private lemma norm_box (M : ℝ) :
    (sieveIdeals (ideal 4) M).image absNorm = oddSquarefrees ⌊M⌋₊ := by
  classical
  ext n
  simp only [oddSquarefrees, mem_filter, mem_Ioc, mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨hn, hs, hc⟩ := mem_filter.mp ha
    exact ⟨⟨Nat.pos_of_ne_zero (norm_squarefree.mp hs).ne_zero, (Set.Finite.mem_toFinset _).mp hn⟩,
      odd_norm hc, norm_squarefree.mp hs⟩
  · rintro ⟨⟨_, hn⟩, ho, hs⟩
    refine ⟨ideal n, mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_,
      norm_squarefree.mpr (by simpa using hs), norm_coprime.mpr ?_⟩, norm_ideal n⟩
    · simpa only [Set.mem_ofPred_eq, norm_ideal] using hn
    · simpa only [norm_ideal, show 4 = 2^2 by decide] using (Nat.coprime_two_right.mpr ho).pow_right 2

private theorem rationalComparisonSieve (HB : HeathBrownTheorem1) (kr : PrimitiveKroneckerCharacters) :
    ∃ (β : RatIdeal → RatIdeal →*₀ ℂ) (g : RatIdeal → RatIdeal),
      IsQuadraticHeckeFamily (ideal 4) β g ∧ FamilySieve (ideal 4) β := by
  classical
  obtain ⟨β, hf, he⟩ := deletionFamily kr 4 (dvd_refl _)
  refine ⟨β, _, hf, ?_⟩
  intro ε hε
  obtain ⟨C, hC, hHB⟩ := HB ε hε
  refine ⟨C, hC, ?_⟩
  intro M N hM hN
  apply SieveBound.congr (H := fun (a b : RatIdeal) => (jacobiSym (absNorm b) (absNorm a) : ℤ))
  · intro z
    have hz := hHB ⌊M⌋₊ ⌊N⌋₊ ((Nat.le_floor_iff (by linarith)).mpr (by simpa using hM))
      ((Nat.le_floor_iff (by linarith)).mpr (by simpa using hN)) (fun n => z (ideal n))
    have inj : Function.Injective (absNorm : RatIdeal → ℕ) := Function.LeftInverse.injective ideal_norm
    rw [← norm_box M, ← norm_box N] at hz
    simp only [sum_image inj.injOn, ideal_norm] at hz
    apply hz.trans
    gcongr
    all_goals exact Nat.floor_le (by linarith)
  · intro a ha b hb
    obtain ⟨_, hs, hc⟩ := mem_filter.mp hb
    have hcp : (absNorm b).Coprime 4 := by simpa only [norm_ideal] using norm_coprime.mp hc
    rw [he _ hs hc _ (odd_norm (mem_filter.mp ha).2.2),
      rough_eq_self_of_coprime (by decide) (norm_squarefree.mp hs) hcp]

/-- Heath-Brown's single Jacobi-symbol sieve implies the per-family bound over ℚ
at every nonzero modulus, including the deletion families at (4). -/
theorem rationalFamilySieve (HB : HeathBrownTheorem1) (kr : PrimitiveKroneckerCharacters)
    (tame : SquarefreeConductorQuotients ℚ) (eval : UnramifiedTwistEvaluation ℚ)
    {χ : RatIdeal → RatIdeal →*₀ ℂ} {f : RatIdeal → RatIdeal}
    {c : RatIdeal} (hc : c ≠ 0) (h : IsQuadraticHeckeFamily c χ f) : FamilySieve c χ := by
  obtain ⟨β, g, hf, hs⟩ := rationalComparisonSieve HB kr
  exact familySieve_acrossModuli tame eval hc (fun he => by simpa [he] using norm_ideal 4) h hf hs

end Rational
end Masullo.QRH.MeanSquare
