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

private theorem jacobiSieve (HB : HeathBrownTheorem1) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
      SieveBound (sieveIdeals (ideal 4) M) (sieveIdeals (ideal 4) N)
        (fun a b => (jacobiSym (absNorm b) (absNorm a) : ℤ)) (C*(M*N)^ε*(M+N)) := by
  classical
  obtain ⟨C, hC, hHB⟩ := HB ε hε
  refine ⟨C, hC, ?_⟩
  intro M N hM hN z
  have hz := hHB ⌊M⌋₊ ⌊N⌋₊ ((Nat.le_floor_iff (by linarith)).mpr (by simpa using hM))
    ((Nat.le_floor_iff (by linarith)).mpr (by simpa using hN)) (fun n => z (ideal n))
  have inj : Function.Injective (absNorm : RatIdeal → ℕ) := Function.LeftInverse.injective ideal_norm
  rw [← norm_box M, ← norm_box N] at hz
  simp only [sum_image inj.injOn, ideal_norm] at hz
  apply hz.trans
  gcongr
  all_goals exact Nat.floor_le (by linarith)

/-- For a fixed deletion, splitting by the removed divisor costs at most the
number of divisors of D in Heath-Brown's estimate. -/
theorem deletionSieve (HB : HeathBrownTheorem1) (D : ℕ) [NeZero D]
    {χ : RatIdeal → RatIdeal →*₀ ℂ}
    (he : ∀ b, Squarefree b → IsCoprime b (ideal 4) → ∀ a, Odd (absNorm a) →
      χ b a = (jacobiSym (rough D (absNorm b)) (absNorm a) : ℤ)) : FamilySieve (ideal 4) χ := by
  classical
  intro ε hε
  obtain ⟨C, hC, hJ⟩ := jacobiSieve HB ε hε
  refine ⟨D.divisors.card * C, by positivity, ?_⟩
  intro M N hM hN
  let key (b : RatIdeal) := smooth D (absNorm b)
  let red (b : RatIdeal) := ideal (rough D (absNorm b))
  have hkey (b) (hb : b ∈ sieveIdeals (ideal 4) N) : key b ∈ D.divisors :=
    Nat.mem_divisors.mpr ⟨smooth_dvd (NeZero.ne D) (norm_squarefree.mp (mem_filter.mp hb).2.1), NeZero.ne D⟩
  rw [show D.divisors.card*C*(M*N)^ε*(M+N) = D.divisors.card*(C*(M*N)^ε*(M+N)) by ring]
  apply SieveBound.of_col_fibres D.divisors key hkey
  intro s _
  apply SieveBound.congr (H := fun a b => (jacobiSym (absNorm (red b)) (absNorm a) : ℤ))
  · apply Comparison.SieveBound.reindex_columns (hJ M N hM hN) red (fun v => ideal (s * absNorm v))
    · intro b hb
      obtain ⟨hn, hs, hc⟩ := mem_filter.mp (mem_filter.mp hb).1
      have hd := rough_dvd D (absNorm b)
      have hsf := norm_squarefree.mp hs
      refine mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr ?_, norm_squarefree.mpr ?_, norm_coprime.mpr ?_⟩
      · change absNorm (ideal (rough D (absNorm b))) ≤ ⌊N⌋₊
        rw [norm_ideal]
        exact (Nat.le_of_dvd (Nat.pos_of_ne_zero hsf.ne_zero) hd).trans ((Set.Finite.mem_toFinset _).mp hn)
      · simpa only [red, norm_ideal] using hsf.squarefree_of_dvd hd
      · simpa only [red, norm_ideal] using (norm_coprime.mp hc).of_dvd_left hd
    · intro b hb
      have e := (mem_filter.mp hb).2
      rw [← e]
      simp only [red, norm_ideal, key, split_parts D (norm_squarefree.mp (mem_filter.mp (mem_filter.mp hb).1).2.1).ne_zero, ideal_norm]
  · intro a ha b hb
    obtain ⟨_, hs, hc⟩ := mem_filter.mp (mem_filter.mp hb).1
    rw [he b hs hc a (odd_norm (mem_filter.mp ha).2.2)]
    simp [red]

/-- Heath-Brown's single Jacobi-symbol sieve implies the per-family bound over ℚ
at every nonzero modulus, including the deletion families at (4). -/
theorem rationalFamilySieve (HB : HeathBrownTheorem1) (kr : PrimitiveKroneckerCharacters)
    (tame : SquarefreeConductorQuotients ℚ) (eval : UnramifiedTwistEvaluation ℚ)
    {χ : RatIdeal → RatIdeal →*₀ ℂ} {f : RatIdeal → RatIdeal}
    {c : RatIdeal} (hc : c ≠ 0) (h : IsQuadraticHeckeFamily c χ f) : FamilySieve c χ := by
  obtain ⟨β, hf, he⟩ := deletionFamily kr 4 (dvd_refl _)
  exact familySieve_acrossModuli tame eval hc (fun hz => by simpa [hz] using norm_ideal 4) h hf
    (deletionSieve HB 4 he)

end Rational
end Masullo.QRH.MeanSquare
