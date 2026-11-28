import Masullo.QRH.MeanSquare.SieveErrors

/-!
# The direct errors `E₄` and `E₅`

On a reduced pair the direct sum splits `d ∣ s g b c` into `d₀ ∣ s g` and `d' ∣ b c`, so that it
has the shape required by `exists_pairForm_le_core` with outer index `d₀`.
-/

noncomputable section

open NumberField Ideal Finset
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

namespace BlockData

variable (D : BlockData)

open Classical in
/-- The divisor weight of a direct error with term `V' ↦ V' T(V')`, outer index `o ∣ s g`. -/
def directTau (pred : ℝ → Prop) (term : ℝ → ℂ) (o a d : Ideal 𝓔) : ℂ :=
  if pred ((absNorm o : ℝ) * absNorm d) then
    mu o * term (√(D.M / absNorm a) / ((absNorm o : ℝ) * absNorm d))
  else 0

open Classical in
/-- On a reduced pair the direct sum separates. -/
theorem directSum_eq (hg : D.g ≠ ⊥) {b c : Ideal 𝓔} (h : IsReducedPair b c)
    (hbg : IsCoprime b D.g) (hcg : IsCoprime c D.g) (pred : ℝ → Prop) (term : ℝ → ℂ) :
    D.directSum pred term b c =
      ∑ o ∈ idealDivisors (sixRad * D.g), ∑ a ∈ D.rows.filter (fun a => IsCoprime a D.g),
        1 * 1 * ((familyEntry a b * familyEntry a c) *
          ∑ d ∈ idealDivisors (b * c), mu d * D.directTau pred term o a d) := by
  have hb : b ≠ ⊥ := h.left.1.1
  have hc : c ≠ ⊥ := h.right.1.1
  have hsg : sixRad * D.g ≠ ⊥ := mul_ne_zero sixRad_ne_bot hg
  have hbc : b * c ≠ ⊥ := mul_ne_zero hb hc
  have hcop : IsCoprime (sixRad * D.g) (b * c) :=
    IsCoprime.mul_left
      (IsCoprime.mul_right (isCoprime_sixRad h.left.1).symm (isCoprime_sixRad h.right.1).symm)
      (IsCoprime.mul_right hbg.symm hcg.symm)
  unfold directSum
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a ha => ?_
  have haS : Starred a := (D.mem_rows (Finset.mem_filter.mp ha).1).1
  have hχ : eisensteinQuadraticCharacter (b * c) a = familyEntry a b * familyEntry a c := by
    simp only [familyEntry]
    exact eisensteinQuadraticCharacter_mul h.left.1 h.right.1 haS.1
  rw [hχ, Finset.sum_filter, sum_idealDivisors_mul_coprime hsg hbc hcop]
  simp only [one_mul]
  rw [← Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun o ho => Finset.sum_congr rfl fun d hd => ?_
  have hco : IsCoprime o d :=
    (hcop.of_isCoprime_of_dvd_left ((mem_idealDivisors hsg).mp ho)).of_isCoprime_of_dvd_right
      ((mem_idealDivisors hbc).mp hd)
  have hmu : mu (o * d) = mu o * mu d := by
    unfold mu
    rw [idealMoebius_mul hco]
    push_cast
    ring
  have hn : (absNorm (o * d) : ℝ) = absNorm o * absNorm d := by
    rw [map_mul, Nat.cast_mul]
  simp only [directTau, hn, hmu]
  split_ifs
  · ring
  · simp

end BlockData

/-- `q = x / (N_o D)` against `x / √D`, with `q √D`. -/
lemma weight_aux {x No Dd : ℝ} (hx : 0 ≤ x) (hNo : 1 ≤ No) (hD : 1 ≤ Dd) :
    x / (No * Dd) * √Dd ≤ x / √Dd := by
  have hd : 1 ≤ √Dd := Real.one_le_sqrt.mpr hD
  have hDd : Dd = √Dd * √Dd := (Real.mul_self_sqrt (by linarith)).symm
  set d := √Dd
  have h0 : 0 < d := by linarith
  have hN0 : 0 < No := by linarith
  have : x / (No * Dd) * d = x / (No * d) := by rw [hDd]; field_simp
  rw [this]
  exact div_le_div_of_nonneg_left hx h0 (le_mul_of_one_le_left h0.le hNo)

/-- The outer divisors `o ∣ s g` cost `O(N(g)^s)`. -/
lemma card_direct_le {Cτ s : ℝ} (hτ : ∀ n : Ideal 𝓔, n ≠ ⊥ →
    ((idealDivisors n).card : ℝ) ≤ Cτ * (absNorm n : ℝ) ^ s) {g : Ideal 𝓔} (hg : g ≠ ⊥) :
    ((idealDivisors (sixRad * g)).card : ℝ) ≤
      Cτ * ((absNorm sixRad : ℝ) ^ s) * (absNorm g : ℝ) ^ s := by
  have h1 := hτ _ (mul_ne_zero sixRad_ne_bot hg)
  rw [map_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] at h1
  linarith

/-- `√(M / N a) / (N o N d) ≤ A / (N o D)` for `N a ≥ B`, `N d ≥ D`. -/
lemma direct_V_le {M B Na No Nd Dd : ℝ} (hM : 0 ≤ M) (hB : 0 < B) (ha : B ≤ Na) (hNo : 1 ≤ No)
    (hD : 1 ≤ Dd) (hd : Dd ≤ Nd) :
    √(M / Na) / (No * Nd) ≤ √(M / B) / (No * Dd) := by
  have hN0 : 0 < No := by linarith
  refine div_le_div₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt ?_) (by positivity) ?_
  · exact div_le_div_of_nonneg_left hM hB ha
  · exact mul_le_mul_of_nonneg_left hd hN0.le

/-- `E₄` (row 4 of the table). -/
theorem blockErrorBound_four (quad : DeloupTuraevTheorem1) {α : ℝ} (hα : 1 ≤ α)
    (hE : ShellExponent α) (W : 𝓢(ℝ, ℂ)) : BlockErrorBound α W 3 := by
  classical
  intro ρ hρ
  set r := ρ / 4
  have hr : 0 < r := by positivity
  obtain ⟨Ct, hCt, hT⟩ := transposedFullCutoff quad hα hE r hr
  set Lb : ℝ → ℝ → ℝ := fun X Y => Ct * (X * Y) ^ r * (Y + X ^ α)
  have hLb : IsCutoffBound Lb := fun X Y hX hY => ⟨by positivity, hT X Y hX hY⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_pairForm_le_core hr
  obtain ⟨Cτ, hCτ0, hτ⟩ := card_idealDivisors_le hr
  set z₁ := zeroMode (directWeight W)
  set s₀ : ℝ := (absNorm sixRad : ℝ) ^ r
  refine ⟨C₁ * (Cτ * s₀) * 4 ^ r * Ct * (6 * ‖z₁‖), by positivity, ?_⟩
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
  set A : ℝ := √(M / B)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hAD : D.A = A := rfl
  set O := idealDivisors (sixRad * g)
  set rows' := D.rows.filter (fun a => IsCoprime a D.g)
  set pred : ℝ → Prop := fun n => 2 * D.A * D.S < n
  set term : ℝ → ℂ := fun V' => V' * z₁
  set τ : Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → ℂ := fun o a d => D.directTau pred term o a d
  set t : Ideal 𝓔 → ℕ → ℕ → ℝ := fun o k l =>
    if 2 * A * D.S < absNorm o * (4 * (2 ^ k * 2 ^ l)) then
      ‖z₁‖ * A / (absNorm o * (2 ^ k * 2 ^ l)) else 0
  set Wt : ℝ := Ct * (4 * B * P) ^ r *
    (3 * (2 * ‖z₁‖ * P) + 2 * (‖z₁‖ * A * (2 * B) ^ α))
  have hWt : 0 ≤ Wt := by positivity
  have hrows : rows' ⊆ sieveIdeals (span {72}) (2 * B) :=
    fun a ha => (D.mem_rows (Finset.mem_filter.mp ha).1).2.2.2
  have hO : ∀ o ∈ O, o ≠ ⊥ := fun o ho =>
    ne_bot_of_mem_idealDivisors (mul_ne_zero sixRad_ne_bot hg0) ho
  have hτb : ∀ o ∈ O, ∀ a ∈ rows', ∀ k l : ℕ, ∀ d₁ ∈ divisorBlock ((2 : ℝ) ^ k),
      ∀ d₂ ∈ divisorBlock ((2 : ℝ) ^ l), ‖τ o a (d₁ * d₂)‖ ≤ t o k l := by
    intro o ho a ha k l d₁ hd₁ d₂ hd₂
    obtain ⟨k1, k2⟩ := norm_le_of_mem_divisorBlock hd₁
    obtain ⟨l1, l2⟩ := norm_le_of_mem_divisorBlock hd₂
    have hn : (absNorm (d₁ * d₂) : ℝ) = absNorm d₁ * absNorm d₂ := by
      rw [map_mul, Nat.cast_mul]
    have hD1 : (1 : ℝ) ≤ 2 ^ k * 2 ^ l :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two)
    have hlo : (2 : ℝ) ^ k * 2 ^ l ≤ absNorm (d₁ * d₂) := by
      rw [hn]; exact mul_le_mul k1 l1 (by positivity) (by positivity)
    have hhi : (absNorm (d₁ * d₂) : ℝ) < 4 * (2 ^ k * 2 ^ l) := by
      rw [hn]; nlinarith [mul_lt_mul'' k2 l2 (by positivity) (by positivity)]
    have hNo := one_le_absNorm (hO o ho)
    simp only [τ, t, BlockData.directTau]
    by_cases hp : pred ((absNorm o : ℝ) * absNorm (d₁ * d₂))
    · have hp' : 2 * A * D.S < absNorm o * (4 * (2 ^ k * 2 ^ l)) :=
        hp.trans_le (mul_le_mul_of_nonneg_left hhi.le (by linarith))
      simp only [hp, hp', ↓reduceIte, term, norm_mul, Complex.norm_real,
        Real.norm_eq_abs]
      have hV := direct_V_le hM0.le (show (0 : ℝ) < B by linarith)
        (D.mem_rows (Finset.mem_filter.mp ha).1).2.1 hNo hD1 hlo
      have hμ : ‖mu o‖ ≤ 1 := norm_mu_le o
      rw [abs_of_nonneg (by positivity)]
      calc ‖mu o‖ * (√(M / absNorm a) / (absNorm o * absNorm (d₁ * d₂)) * ‖z₁‖)
          ≤ 1 * (√(M / B) / (absNorm o * (2 ^ k * 2 ^ l)) * ‖z₁‖) := by
            gcongr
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
      have hD1 : (1 : ℝ) ≤ 2 ^ k * 2 ^ l := one_le_mul_of_one_le_of_one_le hD₁ hD₂
      have hNo := one_le_absNorm (hO o ho)
      have hz := norm_nonneg z₁
      have hN0 : (0 : ℝ) < absNorm o := by linarith
      have hAN : A ≤ 2 * (absNorm o * (2 ^ k * 2 ^ l)) := by
        have : A ≤ A * D.S := le_mul_of_one_le_right hA0 hS
        nlinarith
      have h1 : ‖z₁‖ * A / (absNorm o * (2 ^ k * 2 ^ l)) ≤ 2 * ‖z₁‖ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hAN hz]
      have w1 : ‖z₁‖ * A / (absNorm o * (2 ^ k * 2 ^ l)) * √((2 : ℝ) ^ k * 2 ^ l) ≤
          2 * ‖z₁‖ * √((2 : ℝ) ^ k * 2 ^ l) :=
        mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      exact cutoff_weight_le hCt hr.le (by positivity) (by positivity) (by positivity) hB hP
        hD₁ hD₂ w1 (weight_aux (by positivity) hNo hD1)
    · rw [zero_mul, zero_mul]; exact hWt
  have hκ : ∀ b c, b ∈ sieveShell P → c ∈ sieveShell P → IsCoprime b c →
      reducedCoeff N g u z b ≠ 0 → reducedCoeff N g u z c ≠ 0 →
      D.errFour b c = ∑ o ∈ O, ∑ a ∈ rows',
        (fun _ _ => (1 : ℂ)) o b * (fun _ _ => (1 : ℂ)) o c *
          ((familyEntry a b * familyEntry a c) *
            ∑ d ∈ idealDivisors (b * c), mu d * τ o a d) := by
    intro b c _ _ hbc hb hc
    obtain ⟨hpair, -, hbg, hcg⟩ := isReducedPair_of_reducedCoeff hb hc hbc
    exact D.directSum_eq hg0 hpair hbg hcg pred term
  have key := hC₁ Lb hLb B hB N g u z hP rows' hrows O (fun _ _ => 1) (fun _ _ => 1) τ t
    (lam := 1) hWt (fun o _ b _ => ⟨by simp, by simp⟩) hτb hWb hκ
  refine key.trans ?_
  set Z := localNormSq N g u z
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set Q := 2 * M * N
  have hcard := card_direct_le hτ hg0
  have hloss := losses_le hr.le hM hN hB (hi : B ≤ K) hKM hP
  have hQ3 : ((Q ^ r) ^ 3 : ℝ) ≤ Q ^ ρ * Q ^ (6 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    calc Q ^ (r * ((3 : ℕ) : ℝ)) ≤ Q ^ ρ := Real.rpow_le_rpow_of_exponent_le hQ (by
          simp only [r]; push_cast; linarith)
      _ ≤ Q ^ ρ * Q ^ (6 * δ) := le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow hQ (by positivity))
  have h2B : (2 * B) ^ α = ((2 : ℝ) ^ (i + 1)) ^ α := by rw [pow_succ, mul_comm]
  have hX : 3 * (2 * ‖z₁‖ * P) + 2 * (‖z₁‖ * A * (2 * B) ^ α) ≤
      6 * ‖z₁‖ * (M + P + A * ((2 : ℝ) ^ (i + 1)) ^ α) := by
    rw [h2B]
    nlinarith [mul_nonneg (norm_nonneg z₁) (show 0 ≤ A * ((2 : ℝ) ^ (i + 1)) ^ α by
      positivity), mul_nonneg (norm_nonneg z₁) hM0.le]
  have hY : 0 ≤ M + P + A * ((2 : ℝ) ^ (i + 1)) ^ α := by positivity
  calc C₁ * (2 * P + 1) ^ r * (O.card : ℝ) * Wt * 1 ^ 2 * Z
      ≤ C₁ * (2 * P + 1) ^ r * (Cτ * s₀ * (absNorm g : ℝ) ^ r) * (Ct * (4 * B * P) ^ r *
          (6 * ‖z₁‖ * (M + P + A * ((2 : ℝ) ^ (i + 1)) ^ α))) * 1 ^ 2 * Z := by
        gcongr
        exact mul_le_mul_of_nonneg_left hX (by positivity)
    _ = C₁ * (Cτ * s₀) * Ct * (6 * ‖z₁‖) *
          ((2 * P + 1) ^ r * (absNorm g : ℝ) ^ r * (4 * B * P) ^ r) * Z *
          (M + P + A * ((2 : ℝ) ^ (i + 1)) ^ α) := by ring
    _ ≤ C₁ * (Cτ * s₀) * Ct * (6 * ‖z₁‖) * (4 ^ r * (Q ^ ρ * Q ^ (6 * δ))) * Z *
          (M + P + A * ((2 : ℝ) ^ (i + 1)) ^ α) := by
        have h := hloss.trans (mul_le_mul_of_nonneg_left hQ3 (by positivity))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h (by positivity)) hZ) hY
    _ = _ := by ring

/-- `E₅` (row 5 of the table). -/
theorem blockErrorBound_five (quad : DeloupTuraevTheorem1) {α : ℝ} (hα : 1 ≤ α)
    (hE : ShellExponent α) (W : 𝓢(ℝ, ℂ)) : BlockErrorBound α W 4 := by
  classical
  intro ρ hρ
  set r := ρ / 4
  have hr : 0 < r := by positivity
  obtain ⟨Ct, hCt, hT⟩ := transposedFullCutoff quad hα hE r hr
  set Lb : ℝ → ℝ → ℝ := fun X Y => Ct * (X * Y) ^ r * (Y + X ^ α)
  have hLb : IsCutoffBound Lb := fun X Y hX hY => ⟨by positivity, hT X Y hX hY⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_pairForm_le_core hr
  obtain ⟨Cτ, hCτ0, hτ⟩ := card_idealDivisors_le hr
  obtain ⟨Cf', hCf'⟩ := exists_pow_mul_norm_gaoZhaoTransform_le (directWeight W) 0
  obtain ⟨K', hK'⟩ := exists_card_idealsLe_le
  set Cf := max Cf' 0
  set K := max K' 0
  have hCf0 : 0 ≤ Cf := le_max_right _ _
  have hK0 : 0 ≤ K := le_max_right _ _
  have hCf : ∀ v : ℝ, ‖sqTransform (directWeight W) v‖ ≤ Cf := fun v => by
    have := hCf' (√v) (Real.sqrt_nonneg _)
    rw [pow_zero, one_mul] at this
    exact this.trans (le_max_left _ _)
  set s₀ : ℝ := (absNorm sixRad : ℝ) ^ r
  refine ⟨C₁ * (Cτ * s₀) * 4 ^ r * Ct * (6000 * K * Cf), by positivity, ?_⟩
  intro δ hδ M N K₀ hM hN hK hKM g u z hP i hi
  set D := block W M N K₀ δ g i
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
  have hS0 : 0 ≤ D.S := by linarith
  set A : ℝ := √(M / B)
  have hA0 : 0 ≤ A := Real.sqrt_nonneg _
  have hAD : D.A = A := rfl
  set J := BlockData.nonzeroUpTo D.L
  have hJ : (J.card : ℝ) ≤ K * (100 * D.S ^ 2) := by
    have hL : (1 : ℝ) ≤ 100 * D.S ^ 2 := by nlinarith
    have h1 : J.card ≤ (idealsLe D.L).card := Finset.card_erase_le
    have h2 := hK' D.L hL
    calc (J.card : ℝ) ≤ (idealsLe D.L).card := by exact_mod_cast h1
      _ ≤ K' * (100 * D.S ^ 2) := h2
      _ ≤ K * (100 * D.S ^ 2) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℝ, c₁ = J.card * Cf := ⟨_, rfl⟩
  have hc₁0 : 0 ≤ c₁ := by rw [hc₁]; positivity
  have hc₁K : c₁ ≤ K * (100 * D.S ^ 2) * Cf := by
    rw [hc₁]; exact mul_le_mul_of_nonneg_right hJ hCf0
  have hsum : ∀ V : ℝ, ‖∑ j ∈ J, sqTransform (directWeight W) (V * absNorm j)‖ ≤ c₁ := by
    intro V
    refine (norm_sum_le _ _).trans ?_
    have := Finset.sum_le_card_nsmul J (fun j => ‖sqTransform (directWeight W) (V * absNorm j)‖)
      Cf fun j _ => hCf _
    rw [nsmul_eq_mul] at this
    rw [hc₁]; exact this
  set O := idealDivisors (sixRad * g)
  set rows' := D.rows.filter (fun a => IsCoprime a D.g)
  set pred : ℝ → Prop := fun n => D.A / (5 * D.S) < n ∧ n ≤ 2 * D.A * D.S
  set term : ℝ → ℂ := fun V' =>
    V' * ∑ j ∈ J, sqTransform (directWeight W) (V' * absNorm j)
  set τ : Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → ℂ := fun o a d => D.directTau pred term o a d
  set t : Ideal 𝓔 → ℕ → ℕ → ℝ := fun o k l =>
    if A / (5 * D.S) < absNorm o * (4 * (2 ^ k * 2 ^ l)) then
      c₁ * A / (absNorm o * (2 ^ k * 2 ^ l)) else 0
  set Wt : ℝ := Ct * (4 * B * P) ^ r *
    (3 * (20 * D.S * c₁ * P) + 2 * (c₁ * A * (2 * B) ^ α))
  have hWt : 0 ≤ Wt := by positivity
  have hrows : rows' ⊆ sieveIdeals (span {72}) (2 * B) :=
    fun a ha => (D.mem_rows (Finset.mem_filter.mp ha).1).2.2.2
  have hO : ∀ o ∈ O, o ≠ ⊥ := fun o ho =>
    ne_bot_of_mem_idealDivisors (mul_ne_zero sixRad_ne_bot hg0) ho
  have hτb : ∀ o ∈ O, ∀ a ∈ rows', ∀ k l : ℕ, ∀ d₁ ∈ divisorBlock ((2 : ℝ) ^ k),
      ∀ d₂ ∈ divisorBlock ((2 : ℝ) ^ l), ‖τ o a (d₁ * d₂)‖ ≤ t o k l := by
    intro o ho a ha k l d₁ hd₁ d₂ hd₂
    obtain ⟨k1, k2⟩ := norm_le_of_mem_divisorBlock hd₁
    obtain ⟨l1, l2⟩ := norm_le_of_mem_divisorBlock hd₂
    have hn : (absNorm (d₁ * d₂) : ℝ) = absNorm d₁ * absNorm d₂ := by
      rw [map_mul, Nat.cast_mul]
    have hD1 : (1 : ℝ) ≤ 2 ^ k * 2 ^ l :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two)
    have hlo : (2 : ℝ) ^ k * 2 ^ l ≤ absNorm (d₁ * d₂) := by
      rw [hn]; exact mul_le_mul k1 l1 (by positivity) (by positivity)
    have hhi : (absNorm (d₁ * d₂) : ℝ) < 4 * (2 ^ k * 2 ^ l) := by
      rw [hn]; nlinarith [mul_lt_mul'' k2 l2 (by positivity) (by positivity)]
    have hNo := one_le_absNorm (hO o ho)
    simp only [τ, t, BlockData.directTau]
    by_cases hp : pred ((absNorm o : ℝ) * absNorm (d₁ * d₂))
    · have hp' : A / (5 * D.S) < absNorm o * (4 * (2 ^ k * 2 ^ l)) :=
        hp.1.trans_le (mul_le_mul_of_nonneg_left hhi.le (by linarith))
      simp only [hp, hp', ↓reduceIte, term, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hV := direct_V_le hM0.le (show (0 : ℝ) < B by linarith)
        (D.mem_rows (Finset.mem_filter.mp ha).1).2.1 hNo hD1 hlo
      have hμ : ‖mu o‖ ≤ 1 := norm_mu_le o
      have hs := hsum (√(M / absNorm a) / (absNorm o * absNorm (d₁ * d₂)))
      rw [abs_of_nonneg (by positivity)]
      calc ‖mu o‖ * (√(M / absNorm a) / (absNorm o * absNorm (d₁ * d₂)) *
            ‖∑ j ∈ J, sqTransform (directWeight W)
              (√(M / absNorm a) / (absNorm o * absNorm (d₁ * d₂)) * absNorm j)‖)
          ≤ 1 * (√(M / B) / (absNorm o * (2 ^ k * 2 ^ l)) * c₁) := by
            gcongr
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
      have hD1 : (1 : ℝ) ≤ 2 ^ k * 2 ^ l := one_le_mul_of_one_le_of_one_le hD₁ hD₂
      have hNo := one_le_absNorm (hO o ho)
      have hN0 : (0 : ℝ) < absNorm o := by linarith
      have hAN : A ≤ 20 * D.S * (absNorm o * (2 ^ k * 2 ^ l)) := by
        rw [div_lt_iff₀ (by positivity)] at hbr
        nlinarith
      have h1 : c₁ * A / (absNorm o * (2 ^ k * 2 ^ l)) ≤ 20 * D.S * c₁ := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left hAN hc₁0]
      have w1 : c₁ * A / (absNorm o * (2 ^ k * 2 ^ l)) * √((2 : ℝ) ^ k * 2 ^ l) ≤
          20 * D.S * c₁ * √((2 : ℝ) ^ k * 2 ^ l) :=
        mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      exact cutoff_weight_le hCt hr.le (by positivity) (by positivity) (by positivity) hB hP
        hD₁ hD₂ w1 (weight_aux (by positivity) hNo hD1)
    · rw [zero_mul, zero_mul]; exact hWt
  have hκ : ∀ b c, b ∈ sieveShell P → c ∈ sieveShell P → IsCoprime b c →
      reducedCoeff N g u z b ≠ 0 → reducedCoeff N g u z c ≠ 0 →
      D.errFive b c = ∑ o ∈ O, ∑ a ∈ rows',
        (fun _ _ => (1 : ℂ)) o b * (fun _ _ => (1 : ℂ)) o c *
          ((familyEntry a b * familyEntry a c) *
            ∑ d ∈ idealDivisors (b * c), mu d * τ o a d) := by
    intro b c _ _ hbc hb hc
    obtain ⟨hpair, -, hbg, hcg⟩ := isReducedPair_of_reducedCoeff hb hc hbc
    exact D.directSum_eq hg0 hpair hbg hcg pred term
  have key := hC₁ Lb hLb B hB N g u z hP rows' hrows O (fun _ _ => 1) (fun _ _ => 1) τ t
    (lam := 1) hWt (fun o _ b _ => ⟨by simp, by simp⟩) hτb hWb hκ
  refine key.trans ?_
  set Z := localNormSq N g u z
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set Q := 2 * M * N
  have hcard := card_direct_le hτ hg0
  have hloss := losses_le hr.le hM hN hB (hi : B ≤ K₀) hKM hP
  have hQ3 : ((Q ^ r) ^ 3 : ℝ) ≤ Q ^ ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hQ (by simp only [r]; push_cast; linarith)
  have hS3 : D.S ^ 3 ≤ Q ^ (6 * δ) := by
    have e : D.S = Q ^ δ := rfl
    rw [e, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hQ (by push_cast; linarith)
  have hlossS : (2 * P + 1) ^ r * (absNorm g : ℝ) ^ r * (4 * B * P) ^ r * D.S ^ 3 ≤
      4 ^ r * (Q ^ ρ * Q ^ (6 * δ)) := by
    calc _ ≤ (4 ^ r * Q ^ ρ) * Q ^ (6 * δ) :=
          mul_le_mul (hloss.trans (mul_le_mul_of_nonneg_left hQ3 (by positivity))) hS3
            (by positivity) (by positivity)
      _ = _ := by ring
  have h2B : (2 * B) ^ α = ((2 : ℝ) ^ (i + 1)) ^ α := by rw [pow_succ, mul_comm]
  set y : ℝ := ((2 : ℝ) ^ (i + 1)) ^ α
  have hy : 0 ≤ A * y := by positivity
  have hX : 3 * (20 * D.S * c₁ * P) + 2 * (c₁ * A * (2 * B) ^ α) ≤
      6000 * K * Cf * D.S ^ 3 * (M + P + A * y) := by
    rw [h2B]
    have h60 : 0 ≤ (60 * D.S - 2) * (A * y) := mul_nonneg (by linarith) hy
    have ha : 60 * D.S * P + 2 * (A * y) ≤ 60 * D.S * (M + P + A * y) := by
      nlinarith [mul_nonneg hS0 hM0.le]
    calc 3 * (20 * D.S * c₁ * P) + 2 * (c₁ * A * y) = c₁ * (60 * D.S * P + 2 * (A * y)) := by
          ring
      _ ≤ (K * (100 * D.S ^ 2) * Cf) * (60 * D.S * (M + P + A * y)) :=
          mul_le_mul hc₁K ha (by positivity) (by positivity)
      _ = _ := by ring
  have hY : 0 ≤ M + P + A * y := by positivity
  calc C₁ * (2 * P + 1) ^ r * (O.card : ℝ) * Wt * 1 ^ 2 * Z
      ≤ C₁ * (2 * P + 1) ^ r * (Cτ * s₀ * (absNorm g : ℝ) ^ r) * (Ct * (4 * B * P) ^ r *
          (6000 * K * Cf * D.S ^ 3 * (M + P + A * y))) * 1 ^ 2 * Z := by
        gcongr
        exact mul_le_mul_of_nonneg_left hX (by positivity)
    _ = C₁ * (Cτ * s₀) * Ct * (6000 * K * Cf) *
          ((2 * P + 1) ^ r * (absNorm g : ℝ) ^ r * (4 * B * P) ^ r * D.S ^ 3) * Z *
          (M + P + A * y) := by ring
    _ ≤ C₁ * (Cτ * s₀) * Ct * (6000 * K * Cf) * (4 ^ r * (Q ^ ρ * Q ^ (6 * δ))) * Z *
          (M + P + A * y) := by
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hlossS (by positivity)) hZ) hY
    _ = _ := by ring

end Masullo.QRH.MeanSquare
