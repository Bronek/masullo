import Masullo.QRH.MeanSquare.FamilySieveSpecializations
import Masullo.QRH.MeanSquare.RationalSquarefreeCount

/-! # A rank-one block of arbitrary size over the rationals -/

open NumberField Ideal

namespace Masullo.QRH.MeanSquare.Rational

theorem mem_rational_sieve {a : RatIdeal} {X : ℕ} (h : a ∈ sieveIdeals (ideal 4) X) :
    absNorm a ≤ X ∧ Squarefree a ∧ IsCoprime a (ideal 4) := by
  simpa only [sieveIdeals, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    Nat.floor_natCast] using h

/-- The all-ones test at a rational cutoff. -/
theorem sieveConstant_of_ones {X : ℕ} (hX : 0 < X) {H : RatIdeal → RatIdeal → ℂ}
    (hH : ∀ a ∈ sieveIdeals (ideal 4) X, ∀ b ∈ sieveIdeals (ideal 4) X, H a b = 1)
    {C ε : ℝ} (h : SieveBound (sieveIdeals (ideal 4) X) (sieveIdeals (ideal 4) X) H
      (C * ((X : ℝ) * X)^ε * (X + (X : ℝ)))) :
    (X : ℝ)^(1-2*ε)/648 ≤ C := by
  let s := sieveIdeals (ideal 4) X
  have hc : (X : ℝ)/18 ≤ s.card := card_rational_sieveIdeals X
  have hx : 0 < (X : ℝ) := by exact_mod_cast hX
  have hs : 0 < (s.card : ℝ) := by linarith
  have hrow (a) (ha : a ∈ s) : ∑ b ∈ s, (1 : ℂ) * H a b = s.card := by
    simp [Finset.sum_congr rfl (fun b (hb : b ∈ s) => hH a ha b hb)]
  have h' := h (fun _ => 1)
  change (∑ a ∈ s, ‖∑ b ∈ s, (1 : ℂ) * H a b‖ ^ 2) ≤ _ at h'
  rw [Finset.sum_congr rfl (fun a ha => congrArg (fun v : ℂ => ‖v‖ ^ 2) (hrow a ha))] at h'
  simp only [Finset.sum_const, nsmul_eq_mul, Complex.norm_natCast, norm_one, one_pow, mul_one] at h'
  have h'' : (s.card : ℝ)^2 ≤ C * ((X : ℝ)*X)^ε * (X+X) :=
    (le_of_mul_le_mul_right (a := (s.card : ℝ)) (by simpa [mul_comm] using h') hs)
  rw [← sq, ← Real.rpow_natCast_mul hx.le] at h''
  have hpow : 0 < (X : ℝ)^(2*ε) := Real.rpow_pos_of_pos hx _
  rw [Real.rpow_sub hx, Real.rpow_one]
  apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 648)).mpr
  apply (div_le_iff₀ hpow).mpr
  have hh := pow_le_pow_left₀ (by positivity : 0 ≤ (X : ℝ)/18) hc 2
  apply (mul_le_mul_iff_left₀ hx).mp
  push_cast at h''
  nlinarith

/-- At every positive cutoff there is a Definition 1 family with an all-ones square
block, even though its conductor always divides four times its index. Testing the
constant vector forces the indicated lower bound on every sieve constant. -/
theorem rationalRankOne (kr : PrimitiveKroneckerCharacters) (X : ℕ) (hX : 0 < X) :
    ∃ (χ : RatIdeal → RatIdeal →*₀ ℂ) (f : RatIdeal → RatIdeal),
      IsQuadraticHeckeFamily (ideal 4) χ f ∧
      (HeathBrownTheorem1 → Comparison.FamilySieve (ideal 4) χ) ∧
      (∀ b, absNorm (f b) ∣ 4 * absNorm b) ∧
      (∀ b d, Squarefree b → IsCoprime b (ideal 4) → Squarefree d → IsCoprime d (ideal 4) →
        IsCoprime b d → ∀ a, Odd (absNorm a) → χ (b*d) a = χ b a * χ d a) ∧
      (∀ a ∈ sieveIdeals (ideal 4) X, ∀ b ∈ sieveIdeals (ideal 4) X, χ b a = 1) ∧
      ∀ ε C : ℝ, SieveBound (sieveIdeals (ideal 4) X) (sieveIdeals (ideal 4) X)
        (fun a b => χ b a) (C*((X : ℝ)*X)^ε*(X+(X : ℝ))) → (X : ℝ)^(1-2*ε)/648 ≤ C := by
  let D := 4 * X.factorial
  let : NeZero D := ⟨mul_ne_zero (by decide) (Nat.factorial_ne_zero _)⟩
  obtain ⟨χ, hf, he⟩ := deletionFamily kr D (dvd_mul_right ..)
  have block (a) (ha : a ∈ sieveIdeals (ideal 4) X) (b) (hb : b ∈ sieveIdeals (ideal 4) X) :
      χ b a = 1 := by
    obtain ⟨hbX, hbs, hbc⟩ := mem_rational_sieve hb
    have hbn := (norm_squarefree.mp hbs).ne_zero
    have hdiv : absNorm b ∣ D := (Nat.dvd_factorial (Nat.pos_of_ne_zero hbn) hbX).trans
      (dvd_mul_left ..)
    rw [he _ hbs hbc _ (odd_norm (mem_rational_sieve ha).2.2), rough_eq_one_of_dvd hbn hdiv]
    simp
  refine ⟨χ, _, hf, fun hb => deletionSieve hb D he, fun b => by simpa using deletionConductor_dvd D (absNorm b), ?_, block,
    fun _ _ => sieveConstant_of_ones hX block⟩
  intro b d hb hc hd hdc hbd a ha
  rw [he (b*d) (squarefree_mul_iff.mpr ⟨hbd.isRelPrime, hb, hd⟩) (hc.mul_left hdc) a ha,
    he b hb hc a ha, he d hd hdc a ha, map_mul,
    rough_mul D (norm_squarefree.mp hb).ne_zero (norm_squarefree.mp hd).ne_zero]
  push_cast
  rw [jacobiSym.mul_left, Int.cast_mul]

/-- For any proposed constant and exponent below one half, every sufficiently
large cutoff has a Definition 1 family violating the proposed bound. -/
theorem noUniformRationalSieve (kr : PrimitiveKroneckerCharacters) {ε : ℝ} (hε : ε < 1/2)
    (C : ℝ) : ∀ᶠ X : ℕ in Filter.atTop,
      ∃ (χ : RatIdeal → RatIdeal →*₀ ℂ) (f : RatIdeal → RatIdeal),
        IsQuadraticHeckeFamily (ideal 4) χ f ∧
        ¬ SieveBound (sieveIdeals (ideal 4) X) (sieveIdeals (ideal 4) X)
          (fun a b => χ b a) (C*((X : ℝ)*X)^ε*(X+(X : ℝ))) := by
  have hp := (tendsto_rpow_atTop (by linarith : 0 < 1-2*ε)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hp.eventually_gt_atTop (648*C), Filter.eventually_gt_atTop (0 : ℕ)] with X hx hX
  obtain ⟨χ, f, hf, _, _, _, _, h⟩ := rationalRankOne kr X hX
  refine ⟨χ, f, hf, fun hs => ?_⟩
  change 648*C < (X : ℝ)^(1-2*ε) at hx
  linarith [h ε C hs]

end Masullo.QRH.MeanSquare.Rational
