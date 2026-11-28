import Masullo.QRH.MeanSquare.SieveErrors

/-!
# The second dual error

`E₂` keeps the constant term `f(0)/6` on the divisors `N d ≤ 2 V₀ S`; the weight is bounded
by the divisor count `D ≤ 2 V₀ S` against `m √D` and, via `V₀`, against `A'/√D`.
-/

noncomputable section

open NumberField Ideal Finset
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

namespace BlockData

variable (D : BlockData)

/-- The constant of `E₂`. -/
def c₀ : ℂ := dualWeight D.W 0 / Nat.card 𝓔ˣ

open Classical in
/-- The divisor weight of `E₂`. -/
def errTwoTau (e : Ideal 𝓔) (d : Ideal 𝓔) : ℂ :=
  if (absNorm d : ℝ) ≤ 2 * D.dualV₀ e * D.S then (D.M : ℂ) * D.c₀ * mu e * invNorm e else 0

/-- On a reduced pair the second dual error separates. -/
theorem errTwo_eq (quad : DeloupTuraevTheorem1) (hg : D.g ≠ ⊥)
    {b c : Ideal 𝓔} (h : IsReducedPair b c) :
    D.errTwo b c =
      ∑ o ∈ idealDivisors (sixRad * D.g) ×ˢ idealDivisors sixRad, ∑ a ∈ D.rows,
        (resid (generator (o.1 * o.2)) b * invSqrtNorm b) *
          (resid (generator (o.1 * o.2)) c * invSqrtNorm c) *
          ((familyEntry a b * familyEntry a c) *
            ∑ d ∈ idealDivisors (b * c), mu d * D.errTwoTau o.1 d) := by
  classical
  have hb : b ≠ ⊥ := h.left.1.1
  have hc : c ≠ ⊥ := h.right.1.1
  have hsg : sixRad * D.g ≠ ⊥ := mul_ne_zero sixRad_ne_bot hg
  have hbc : b * c ≠ ⊥ := mul_ne_zero hb hc
  have hpb : (0 : ℝ) < absNorm b := lt_of_lt_of_le one_pos (one_le_absNorm hb)
  have hpc : (0 : ℝ) < absNorm c := lt_of_lt_of_le one_pos (one_le_absNorm hc)
  rw [errTwo, dualSum, Finset.sum_product]
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun a₁ ha₁ =>
    Finset.sum_congr rfl fun a₂ ha₂ => ?_
  have he0 := ne_bot_of_mem_idealDivisors hsg he
  have ha₁0 := ne_bot_of_mem_idealDivisors sixRad_ne_bot ha₁
  have ha₂s : Starred a₂ := starred_of_mem_sieveIdeals' (Finset.mem_filter.mp ha₂).1
  have hχ := dualChar_eq quad h he0 ha₁0 ha₂s.1
  have hpe : (0 : ℝ) < absNorm e := lt_of_lt_of_le one_pos (one_le_absNorm he0)
  simp only
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  unfold errTwoTau
  have hsq : ((√((absNorm b * absNorm c : ℕ) : ℝ) : ℝ) : ℂ) =
      ((√(absNorm b : ℝ) : ℝ) : ℂ) * ((√(absNorm c : ℝ) : ℝ) : ℂ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _), Complex.ofReal_mul]
  have hx : ((√(absNorm b : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpb).ne'
  have hy : ((√(absNorm c : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr hpc).ne'
  have hn : ((absNorm e : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hpe.ne'
  split_ifs with hp
  · simp only [dualCoeff, c₀, invSqrtNorm_apply, invNorm_apply, map_mul, hsq]
    push_cast
    linear_combination ((D.M : ℂ) * mu e * mu d * (dualWeight D.W 0 / Nat.card 𝓔ˣ) *
      ((absNorm e : ℕ) : ℂ)⁻¹ * ((√(absNorm b : ℝ) : ℝ) : ℂ)⁻¹ *
      ((√(absNorm c : ℝ) : ℝ) : ℂ)⁻¹) * hχ
  · simp

end BlockData

/-- Row 2 of the table: `q = z M / (E √D)` against `z M √D` and `2 z P S √(M/B) / √D` when
`D ≤ 2 V₀ S`. -/
lemma errTwo_weight {z M B P E S Dd : ℝ} (hz : 0 ≤ z) (hM : 0 < M) (hB : 1 ≤ B) (hP : 0 < P)
    (hE : 1 ≤ E) (hS : 1 ≤ S) (hD : 1 ≤ Dd) (hbr : Dd ≤ 2 * (P * √E / √(B * M)) * S) :
    z * M / E * √Dd ≤ z * M * √Dd ∧
      z * M / E * √Dd ≤ 2 * z * P * S * √(M / B) / √Dd := by
  rw [Real.sqrt_div' _ (by linarith : (0 : ℝ) ≤ B), Real.sqrt_mul (by linarith)] at *
  have hMa : M = √M * √M := (Real.mul_self_sqrt hM.le).symm
  have hDd : Dd = √Dd * √Dd := (Real.mul_self_sqrt (by linarith)).symm
  have hEe : E = √E * √E := (Real.mul_self_sqrt (by linarith)).symm
  set a := √M
  set b := √B
  set e := √E
  set d := √Dd
  have ha : 0 < a := Real.sqrt_pos.mpr hM
  have hb : 1 ≤ b := Real.one_le_sqrt.mpr hB
  have he : 1 ≤ e := Real.one_le_sqrt.mpr hE
  have hd : 1 ≤ d := Real.one_le_sqrt.mpr hD
  have hbr' : Dd * (b * a) ≤ 2 * P * e * S := by
    have h0 : 0 < b * a := by positivity
    have h1 : 2 * (P * e / (b * a)) * S = (2 * P * e * S) / (b * a) := by ring
    rw [h1, le_div_iff₀ h0] at hbr
    exact hbr
  constructor
  · calc z * M / E * d ≤ z * M / 1 * d := by gcongr
      _ = _ := by rw [div_one]
  · rw [le_div_iff₀ (by positivity)]
    have h1 : z * M / E * d * d = z * M * Dd / E := by rw [hDd]; ring
    rw [h1, div_le_iff₀ (by positivity)]
    have h2 : z * M * Dd * b ≤ z * a * (2 * P * e * S) := by
      have := mul_le_mul_of_nonneg_left hbr' (mul_nonneg hz ha.le)
      calc z * M * Dd * b = z * a * (Dd * (b * a)) := by rw [hMa]; ring
        _ ≤ _ := this
    have h5 : 2 * z * P * S * a * e ≤ 2 * z * P * S * a * E := by
      rw [hEe]
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith) he) (by positivity)
    refine le_of_mul_le_mul_right ?_ (by linarith : (0 : ℝ) < b)
    calc z * M * Dd * b ≤ z * a * (2 * P * e * S) := h2
      _ = 2 * z * P * S * a * e := by ring
      _ ≤ 2 * z * P * S * a * E := h5
      _ = _ := by field_simp

/-- `E₂` (row 2 of the table). -/
theorem blockErrorBound_two (quad : DeloupTuraevTheorem1) {α : ℝ} (hα : 1 ≤ α)
    (hE : ShellExponent α) (W : 𝓢(ℝ, ℂ)) : BlockErrorBound α W 1 := by
  classical
  intro ρ hρ
  set r := ρ / 4
  have hr : 0 < r := by positivity
  obtain ⟨Ct, hCt, hT⟩ := transposedFullCutoff quad hα hE r hr
  set Lb : ℝ → ℝ → ℝ := fun X Y => Ct * (X * Y) ^ r * (Y + X ^ α)
  have hLb : IsCutoffBound Lb := fun X Y hX hY => ⟨by positivity, hT X Y hX hY⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_pairForm_le_core hr
  obtain ⟨Cτ, hCτ0, hτ⟩ := card_idealDivisors_le hr
  set z₀ : ℂ := dualWeight W 0 / Nat.card 𝓔ˣ
  set s₀ : ℝ := ((absNorm sixRad : ℝ) ^ r) ^ 2
  refine ⟨C₁ * (Cτ ^ 2 * s₀) * 4 ^ r * Ct * (4 * ‖z₀‖), by positivity, ?_⟩
  intro δ hδ M N K hM hN hK hKM g u z hP i hi
  set D := block W M N K δ g i
  have hg0 : g ≠ ⊥ := by
    rintro rfl
    rw [absNorm_bot, Nat.cast_zero, div_zero] at hP
    linarith
  set P := N / absNorm g with hPdef
  set B : ℝ := 2 ^ i
  have hB : 1 ≤ B := one_le_pow₀ one_le_two
  have hM0 : 0 < M := by linarith
  have hP0 : 0 < P := by linarith
  have hQ : 1 ≤ 2 * M * N := by nlinarith
  have hS : 1 ≤ D.S := Real.one_le_rpow hQ hδ.le
  set O := idealDivisors (sixRad * g) ×ˢ idealDivisors sixRad
  set τ : Ideal 𝓔 × Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → ℂ := fun o _ d => D.errTwoTau o.1 d
  set t : Ideal 𝓔 × Ideal 𝓔 → ℕ → ℕ → ℝ := fun o k l =>
    if 2 ^ k * 2 ^ l ≤ 2 * D.dualV₀ o.1 * D.S then ‖z₀‖ * M / (absNorm o.1 : ℝ) else 0
  set Wt : ℝ := Ct * (4 * B * P) ^ r *
    (3 * (‖z₀‖ * M * P) + 2 * (2 * ‖z₀‖ * P * D.S * √(M / B) * (2 * B) ^ α))
  have hWt : 0 ≤ Wt := by positivity
  have hrows : D.rows ⊆ sieveIdeals (span {72}) (2 * B) := fun a ha => (D.mem_rows ha).2.2.2
  have hO : ∀ o ∈ O, o.1 ≠ ⊥ := fun o ho =>
    ne_bot_of_mem_idealDivisors (mul_ne_zero sixRad_ne_bot hg0) (Finset.mem_product.mp ho).1
  have hτb : ∀ o ∈ O, ∀ a ∈ D.rows, ∀ k l : ℕ, ∀ d₁ ∈ divisorBlock ((2 : ℝ) ^ k),
      ∀ d₂ ∈ divisorBlock ((2 : ℝ) ^ l), ‖τ o a (d₁ * d₂)‖ ≤ t o k l := by
    intro o ho a ha k l d₁ hd₁ d₂ hd₂
    obtain ⟨k1, k2⟩ := norm_le_of_mem_divisorBlock hd₁
    obtain ⟨l1, l2⟩ := norm_le_of_mem_divisorBlock hd₂
    have hn : (absNorm (d₁ * d₂) : ℝ) = absNorm d₁ * absNorm d₂ := by
      rw [map_mul, Nat.cast_mul]
    have hlo : (2 : ℝ) ^ k * 2 ^ l ≤ absNorm (d₁ * d₂) := by
      rw [hn]; exact mul_le_mul k1 l1 (by positivity) (by positivity)
    have hE1 := one_le_absNorm (hO o ho)
    simp only [τ, t, BlockData.errTwoTau]
    by_cases hp : (absNorm (d₁ * d₂) : ℝ) ≤ 2 * D.dualV₀ o.1 * D.S
    · simp only [hp, hlo.trans hp, ↓reduceIte]
      rw [norm_mul, norm_mul, norm_mul, invNorm_apply]
      have h2 : ‖(((absNorm o.1 : ℝ)⁻¹ : ℝ) : ℂ)‖ = (absNorm o.1 : ℝ)⁻¹ := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      change ‖((M : ℝ) : ℂ)‖ * ‖z₀‖ * ‖mu o.1‖ * ‖(((absNorm o.1 : ℝ)⁻¹ : ℝ) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_of_nonneg hM0.le, h2]
      calc M * ‖z₀‖ * ‖mu o.1‖ * (absNorm o.1 : ℝ)⁻¹ ≤ M * ‖z₀‖ * 1 * (absNorm o.1 : ℝ)⁻¹ := by
            gcongr; exact norm_mu_le _
        _ = _ := by ring
    · simp only [hp, ↓reduceIte, norm_zero]
      split_ifs <;> positivity
  have hWb : ∀ o ∈ O, ∀ k l : ℕ, (2 : ℝ) ^ k ≤ 2 * P → (2 : ℝ) ^ l ≤ 2 * P →
      t o k l * √((2 : ℝ) ^ k * 2 ^ l) *
        √(Lb (2 * B) (2 * P / 2 ^ k) * Lb (2 * B) (2 * P / 2 ^ l)) ≤ Wt := by
    intro o ho k l _ _
    simp only [t]
    split_ifs with hbr
    · have hD₁ : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
      have hD₂ : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ one_le_two
      obtain ⟨w1, w2⟩ := errTwo_weight (norm_nonneg z₀) hM0 hB hP0 (one_le_absNorm (hO o ho))
        hS (one_le_mul_of_one_le_of_one_le hD₁ hD₂) hbr
      exact cutoff_weight_le hCt hr.le (by positivity) (by positivity) (by positivity) hB hP
        hD₁ hD₂ w1 w2
    · rw [zero_mul, zero_mul]; exact hWt
  have hκ : ∀ b c, b ∈ sieveShell P → c ∈ sieveShell P → IsCoprime b c →
      reducedCoeff N g u z b ≠ 0 → reducedCoeff N g u z c ≠ 0 →
      D.err 1 b c = ∑ o ∈ O, ∑ a ∈ D.rows,
        (resid (generator (o.1 * o.2)) b * invSqrtNorm b) *
          (resid (generator (o.1 * o.2)) c * invSqrtNorm c) *
          ((familyEntry a b * familyEntry a c) *
            ∑ d ∈ idealDivisors (b * c), mu d * τ o a d) := by
    intro b c _ _ hbc hb hc
    obtain ⟨hpair, -⟩ := isReducedPair_of_reducedCoeff hb hc hbc
    exact D.errTwo_eq quad hg0 hpair
  have hα' : ∀ o ∈ O, ∀ b ∈ sieveShell P,
      ‖resid (generator (o.1 * o.2)) b * invSqrtNorm b‖ ≤ (√P)⁻¹ ∧
        ‖resid (generator (o.1 * o.2)) b * invSqrtNorm b‖ ≤ (√P)⁻¹ := by
    intro o _ b hb
    obtain ⟨-, -, hlt, -⟩ := starred_of_mem_sieveShell hb
    have h : ‖resid (generator (o.1 * o.2)) b * invSqrtNorm b‖ ≤ (√P)⁻¹ := by
      rw [norm_mul]
      calc _ ≤ 1 * (√P)⁻¹ := mul_le_mul (norm_resid_le _ _) (norm_invSqrtNorm_le hP0 hlt.le)
            (norm_nonneg _) zero_le_one
        _ = _ := one_mul _
    exact ⟨h, h⟩
  have key := hC₁ Lb hLb B hB N g u z hP D.rows hrows O
    (fun o b => resid (generator (o.1 * o.2)) b * invSqrtNorm b)
    (fun o b => resid (generator (o.1 * o.2)) b * invSqrtNorm b) τ t
    (lam := (√P)⁻¹) hWt hα' hτb hWb hκ
  refine key.trans ?_
  set Z := localNormSq N g u z
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set Q := 2 * M * N
  have hcard := card_outer_le hτ hg0
  have hloss := losses_le hr.le hM hN hB (hi : B ≤ K) hKM hP
  have hQ3 : ((Q ^ r) ^ 3 : ℝ) * Q ^ δ ≤ Q ^ ρ * Q ^ (6 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact mul_le_mul (Real.rpow_le_rpow_of_exponent_le hQ (by
          simp only [r]; push_cast; linarith))
      (Real.rpow_le_rpow_of_exponent_le hQ (by linarith)) (by positivity) (by positivity)
  have hl : ((√P)⁻¹) ^ 2 = P⁻¹ := by rw [inv_pow, Real.sq_sqrt hP0.le]
  have h2B : (2 * B) ^ α = ((2 : ℝ) ^ (i + 1)) ^ α := by rw [pow_succ, mul_comm]
  have hSD : D.S = Q ^ δ := rfl
  have hX : Wt * P⁻¹ ≤ Ct * (4 * B * P) ^ r *
      (4 * ‖z₀‖ * D.S * (M + P + √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α)) := by
    have e : Wt * P⁻¹ = Ct * (4 * B * P) ^ r *
        (3 * (‖z₀‖ * M) + 4 * ‖z₀‖ * D.S * (√(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α)) := by
      simp only [Wt]; rw [h2B]; field_simp; ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hz := norm_nonneg z₀
    have hY : 0 ≤ √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α := by positivity
    nlinarith [mul_nonneg hz hM0.le, mul_nonneg hz hP0.le, mul_nonneg hz hY,
      mul_nonneg (mul_nonneg hz hM0.le) (sub_nonneg.mpr hS),
      mul_nonneg (mul_nonneg hz hP0.le) (sub_nonneg.mpr hS)]
  have hY : 0 ≤ M + P + √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α := by positivity
  calc C₁ * (2 * P + 1) ^ r * (O.card : ℝ) * Wt * ((√P)⁻¹) ^ 2 * Z
      = C₁ * (2 * P + 1) ^ r * (O.card : ℝ) * (Wt * P⁻¹) * Z := by rw [hl]; ring
    _ ≤ C₁ * (2 * P + 1) ^ r * (Cτ ^ 2 * s₀ * (absNorm g : ℝ) ^ r) * (Ct * (4 * B * P) ^ r *
          (4 * ‖z₀‖ * D.S * (M + P + √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α))) * Z := by
        gcongr
    _ = C₁ * (Cτ ^ 2 * s₀) * Ct * (4 * ‖z₀‖) *
          (((2 * P + 1) ^ r * (absNorm g : ℝ) ^ r * (4 * B * P) ^ r) * D.S) * Z *
          (M + P + √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α) := by ring
    _ ≤ C₁ * (Cτ ^ 2 * s₀) * Ct * (4 * ‖z₀‖) * (4 ^ r * (Q ^ ρ * Q ^ (6 * δ))) * Z *
          (M + P + √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α) := by
        have h := (mul_le_mul_of_nonneg_right hloss (by positivity : 0 ≤ D.S)).trans
          ((mul_le_mul_of_nonneg_left hQ3 (by positivity : (0 : ℝ) ≤ 4 ^ r)).trans_eq' (by
            rw [hSD]; ring))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h (by positivity)) hZ) hY
    _ = _ := by ring

end Masullo.QRH.MeanSquare
