import Masullo.QRH.MeanSquare.SieveErrors

/-!
# The middle dual error `E₃`

`E₃` is the dual error with the kernel `Σ_{j ∈ J} T f(C(a, d, j) x_b x_c)`: the dependence of
the transformed argument on `(b, c)` is only through the factors `x_b = √(N b / P)`, so the
reduction `exists_pairForm_le_core` carries over with an extra factor `#J`
(`exists_pairForm_le_core_sqTransform`).
-/

noncomputable section

open NumberField Ideal Finset
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

open Classical in
/-- `exists_pairForm_le_core` for a kernel with the transformed inner sum of `E₃`. -/
theorem exists_pairForm_le_core_sqTransform (f : 𝓢(ℝ, ℂ)) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ (0 : ℝ),
    ∀ Lb : ℝ → ℝ → ℝ, IsCutoffBound Lb → ∀ B : ℝ, 1 ≤ B →
    ∀ (N : ℝ) (g : Ideal 𝓔) (u : QuadraticFamilyClass) (z : Ideal 𝓔 → ℂ), 1 ≤ N / absNorm g →
    ∀ rows : Finset (Ideal 𝓔), rows ⊆ sieveIdeals (span {72}) (2 * B) →
    ∀ {ι : Type} (O : Finset ι) (α α' : ι → Ideal 𝓔 → ℂ) (τ : ι → Ideal 𝓔 → Ideal 𝓔 → ℂ)
      (t : ι → ℕ → ℕ → ℝ) (J : Finset (Ideal 𝓔))
      (Cs : ι → Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → ℝ) (x : Ideal 𝓔 → ℝ)
      {Wt lam : ℝ} {κ : Ideal 𝓔 → Ideal 𝓔 → ℂ}, 0 ≤ Wt →
      (∀ o a d j, 0 < Cs o a d j) → (∀ b ∈ sieveShell (N / absNorm g), 1 ≤ x b ∧ x b ≤ 2) →
      (∀ o ∈ O, ∀ b ∈ sieveShell (N / absNorm g), ‖α o b‖ ≤ lam ∧ ‖α' o b‖ ≤ lam) →
      (∀ o ∈ O, ∀ a ∈ rows, ∀ i k : ℕ, ∀ d₁ ∈ divisorBlock ((2 : ℝ) ^ i),
        ∀ d₂ ∈ divisorBlock ((2 : ℝ) ^ k), ‖τ o a (d₁ * d₂)‖ ≤ t o i k) →
      (∀ o ∈ O, ∀ i k : ℕ, (2 : ℝ) ^ i ≤ 2 * (N / absNorm g) →
        (2 : ℝ) ^ k ≤ 2 * (N / absNorm g) →
        t o i k * √((2 : ℝ) ^ i * 2 ^ k) * √(Lb (2 * B) (2 * (N / absNorm g) / 2 ^ i) *
          Lb (2 * B) (2 * (N / absNorm g) / 2 ^ k)) ≤ Wt) →
      (∀ b c, b ∈ sieveShell (N / absNorm g) → c ∈ sieveShell (N / absNorm g) →
        IsCoprime b c → reducedCoeff N g u z b ≠ 0 → reducedCoeff N g u z c ≠ 0 →
        κ b c = ∑ o ∈ O, ∑ a ∈ rows, α o b * α' o c *
          ((familyEntry a b * familyEntry a c) * ∑ d ∈ idealDivisors (b * c),
            mu d * τ o a d * ∑ j ∈ J, sqTransform f (Cs o a d j * (x b * x c)))) →
      ‖pairForm N g u z κ‖ ≤
        C * (2 * (N / absNorm g) + 1) ^ η * O.card * J.card * Wt * lam ^ 2 *
          localNormSq N g u z := by
  obtain ⟨C, hC0, hC⟩ := exists_error_separation_sqTransform f hη
  refine ⟨C, hC0, fun Lb hLb B hB N g u z hP rows hrows ι O α α' τ t J Cs x Wt lam κ hWt hCs hx
    hα hτ hW hκ => ?_⟩
  set P := N / absNorm g
  set w := reducedCoeff N g u z
  set Z := localNormSq N g u z
  have hZ := sum_reducedCoeff_sq_le N g u z
  have hv : ∀ o ∈ O, ∀ f : Ideal 𝓔 → ℂ, (∀ b ∈ sieveShell P, ‖f b‖ ≤ lam) →
      √(∑ b ∈ sieveShell P, ‖w b * f b‖ ^ 2) ≤ |lam| * √Z := by
    intro o ho f hf
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ b ∈ sieveShell P, ‖w b * f b‖ ^ 2 ≤ ∑ b ∈ sieveShell P, lam ^ 2 * ‖w b‖ ^ 2 :=
          Finset.sum_le_sum fun b hb => by
            rw [norm_mul, mul_pow, mul_comm]
            gcongr
            exact hf b hb
      _ = lam ^ 2 * ∑ b ∈ sieveShell P, ‖w b‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ lam ^ 2 * Z := by gcongr
  refine (norm_pairForm_le_sum O (fun _ => rows) α α' _ hκ).trans ?_
  have hterm : ∀ o ∈ O, ∑ a ∈ rows, ‖∑ p ∈ reducedPairs P, (w p.1 * α o p.1) *
      (conj (w p.2) * α' o p.2) * ((familyEntry a p.1 * familyEntry a p.2) *
        ∑ d ∈ idealDivisors (p.1 * p.2), mu d * τ o a d *
          ∑ j ∈ J, sqTransform f (Cs o a d j * (x p.1 * x p.2)))‖ ≤
      C * (2 * P + 1) ^ η * J.card * Wt * lam ^ 2 * Z := by
    intro o ho
    have h := hC Lb hLb B P hB hP rows hrows J (Cs o) x (hCs o) hx (fun b => w b * α o b)
      (fun c => conj (w c) * α' o c) (τ o) (t o) hWt (hτ o ho) (hW o ho)
    have h1 := hv o ho (α o) fun b hb => (hα o ho b hb).1
    have h2 : √(∑ c ∈ sieveShell P, ‖conj (w c) * α' o c‖ ^ 2) ≤ |lam| * √Z := by
      have := hv o ho (α' o) fun b hb => (hα o ho b hb).2
      simpa only [norm_mul, RCLike.norm_conj] using this
    have e : ∀ a, ∑ p ∈ reducedPairs P, (w p.1 * α o p.1) * (conj (w p.2) * α' o p.2) *
        ((familyEntry a p.1 * familyEntry a p.2) *
          ∑ d ∈ idealDivisors (p.1 * p.2), mu d * τ o a d *
            ∑ j ∈ J, sqTransform f (Cs o a d j * (x p.1 * x p.2))) =
        ∑ p ∈ reducedPairs P, (w p.1 * α o p.1) * (conj (w p.2) * α' o p.2) *
          (familyEntry a p.1 * familyEntry a p.2) *
          ∑ d ∈ idealDivisors (p.1 * p.2), mu d * τ o a d *
            ∑ j ∈ J, sqTransform f (Cs o a d j * (x p.1 * x p.2)) :=
      fun a => Finset.sum_congr rfl fun p _ => by ring
    simp only [e]
    refine h.trans ?_
    have hc : 0 ≤ C * (2 * P + 1) ^ η * J.card * Wt := by positivity
    calc C * (2 * P + 1) ^ η * J.card * Wt * √(∑ b ∈ sieveShell P, ‖w b * α o b‖ ^ 2) *
          √(∑ c ∈ sieveShell P, ‖conj (w c) * α' o c‖ ^ 2)
        ≤ C * (2 * P + 1) ^ η * J.card * Wt * (|lam| * √Z) * (|lam| * √Z) := by gcongr
      _ = C * (2 * P + 1) ^ η * J.card * Wt * lam ^ 2 * Z := by
        rw [show C * (2 * P + 1) ^ η * J.card * Wt * (|lam| * √Z) * (|lam| * √Z) =
          C * (2 * P + 1) ^ η * J.card * Wt * (|lam| * |lam|) * (√Z * √Z) by ring,
          abs_mul_abs_self,
          Real.mul_self_sqrt ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hZ)]
        ring
  calc _ ≤ ∑ o ∈ O, C * (2 * P + 1) ^ η * J.card * Wt * lam ^ 2 * Z :=
        Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- Row 3 of the table: `q = √M / (√E √B √D)` against `min(20 S (M/P) √D, A/√D)` when
`D > V₀ / (5 S) / 4`. -/
lemma errThree_weight {M B P E S Dd : ℝ} (hM : 0 < M) (hB : 1 ≤ B) (hP : 0 < P)
    (hE : 1 ≤ E) (hS : 1 ≤ S) (hD : 1 ≤ Dd)
    (hbr : P * √E / √(B * M) / (5 * S) < 4 * Dd) :
    √M / (√E * √B) / Dd * √Dd ≤ 20 * S * M / P * √Dd ∧
      √M / (√E * √B) / Dd * √Dd ≤ √(M / B) / √Dd := by
  rw [Real.sqrt_div' _ (by linarith : (0 : ℝ) ≤ B), Real.sqrt_mul (by linarith)] at *
  have hMa : M = √M * √M := (Real.mul_self_sqrt hM.le).symm
  have hDd : Dd = √Dd * √Dd := (Real.mul_self_sqrt (by linarith)).symm
  set a := √M
  set b := √B
  set e := √E
  set d := √Dd
  have ha : 0 < a := Real.sqrt_pos.mpr hM
  have hb : 1 ≤ b := Real.one_le_sqrt.mpr hB
  have he : 1 ≤ e := Real.one_le_sqrt.mpr hE
  have hd : 1 ≤ d := Real.one_le_sqrt.mpr hD
  have hq : a / (e * b) / Dd * d = a / (e * b * d) := by
    rw [hDd]; field_simp
  have hbr' : P * e < 20 * S * Dd * (b * a) := by
    have h0 : 0 < b * a := by positivity
    rw [div_div, div_lt_iff₀ (by positivity)] at hbr
    nlinarith
  have hP' : P ≤ 20 * S * (d * d) * (b * a) := by
    have h1 : P ≤ P * e := le_mul_of_one_le_right hP.le he
    rw [← hDd]; linarith
  rw [hq]
  constructor
  · rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hP]
    calc a * P ≤ a * (20 * S * (d * d) * (b * a)) := by gcongr
      _ = 20 * S * (a * a) * d * (1 * b * d) := by ring
      _ ≤ 20 * S * (a * a) * d * (e * b * d) := by gcongr
      _ = _ := by rw [← hMa]
  · calc a / (e * b * d) ≤ a / (1 * b * d) := by gcongr
      _ = (a / b) / d := by field_simp

/-- The transformed argument of `E₃` separates into a `(b, c)`-free part and `x_b x_c`. -/
lemma sqrt_div_mul_eq {Ne Nb Nc Na M P Nd Nj : ℝ} (hNe : 0 ≤ Ne) (hNb : 0 ≤ Nb) (hNc : 0 ≤ Nc)
    (hNa : 0 ≤ Na) (hM : 0 ≤ M) (hP : 0 < P) :
    √(Ne * Nb * Nc / M / Na) / Nd * Nj =
      √(Ne / M / Na) * P * Nj / Nd * (√(Nb / P) * √(Nc / P)) := by
  have hX : 0 ≤ Ne / M / Na := by positivity
  have e : Ne * Nb * Nc / M / Na = Ne / M / Na * Nb * Nc := by ring
  rw [e, Real.sqrt_mul (by positivity), Real.sqrt_mul hX, Real.sqrt_div hNb,
    Real.sqrt_div hNc]
  have hs : 0 < √P := Real.sqrt_pos.mpr hP
  have hPs : P = √P * √P := (Real.mul_self_sqrt hP.le).symm
  generalize √P = s at hs hPs
  subst hPs
  field_simp

lemma absNorm_pos_real {a : Ideal 𝓔} (ha : a ≠ ⊥) : (0 : ℝ) < absNorm a :=
  lt_of_lt_of_le one_pos (one_le_absNorm ha)

/-- `E₃` (row 3 of the table). -/
theorem blockErrorBound_three (quad : DeloupTuraevTheorem1) {α : ℝ} (hα : 1 ≤ α)
    (hE : ShellExponent α) (W : 𝓢(ℝ, ℂ)) : BlockErrorBound α W 2 := by
  classical
  intro ρ hρ
  set r := ρ / 4
  have hr : 0 < r := by positivity
  obtain ⟨Ct, hCt, hT⟩ := transposedFullCutoff quad hα hE r hr
  set Lb : ℝ → ℝ → ℝ := fun X Y => Ct * (X * Y) ^ r * (Y + X ^ α)
  have hLb : IsCutoffBound Lb := fun X Y hX hY => ⟨by positivity, hT X Y hX hY⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_pairForm_le_core_sqTransform (dualWeight W) hr
  obtain ⟨Cτ, hCτ0, hτ⟩ := card_idealDivisors_le hr
  obtain ⟨K₀, hK₀⟩ := exists_card_idealsLe_le
  set K' := max K₀ 0
  have hK'0 : 0 ≤ K' := le_max_right _ _
  set s₀ : ℝ := ((absNorm sixRad : ℝ) ^ r) ^ 2
  refine ⟨C₁ * (Cτ ^ 2 * s₀) * 4 ^ r * Ct * (60 * (K' * 100)), by positivity, ?_⟩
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
  set J := BlockData.nonzeroUpTo D.L
  set pred : ℝ → ℝ → Prop := fun V₀ n => V₀ / (5 * D.S) < n ∧ n ≤ 2 * V₀ * D.S
  set τ : Ideal 𝓔 × Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → ℂ :=
    fun o a d => D.dualTau pred (fun _ => (1 : ℂ)) ⊥ ⊥ o.1 o.2 a d
  set t : Ideal 𝓔 × Ideal 𝓔 → ℕ → ℕ → ℝ := fun o k l =>
    if D.dualV₀ o.1 / (5 * D.S) < 4 * (2 ^ k * 2 ^ l) then
      √M / (√(absNorm o.1 : ℝ) * √B) / (2 ^ k * 2 ^ l) else 0
  set Cv : Ideal 𝓔 × Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → ℝ := fun o a d j =>
    √(absNorm o.1 / M / absNorm (o.2 * a)) * P * absNorm j / absNorm d
  set Cs : Ideal 𝓔 × Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → ℝ := fun o a d j =>
    if 0 < Cv o a d j then Cv o a d j else 1
  set x : Ideal 𝓔 → ℝ := fun b => √(absNorm b / P)
  set Wt : ℝ := Ct * (4 * B * P) ^ r *
    (3 * (20 * D.S * M / P * P) + 2 * (√(M / B) * (2 * B) ^ α))
  have hWt : 0 ≤ Wt := by positivity
  have hCs : ∀ o a d j, 0 < Cs o a d j := by
    intro o a d j
    simp only [Cs]
    split_ifs with h
    · exact h
    · exact one_pos
  have hx : ∀ b ∈ sieveShell P, 1 ≤ x b ∧ x b ≤ 2 := by
    intro b hb
    obtain ⟨-, -, h1, h2⟩ := starred_of_mem_sieveShell hb
    refine ⟨Real.one_le_sqrt.mpr ((one_le_div hP0).mpr h1.le), ?_⟩
    rw [Real.sqrt_le_left (by norm_num : (0 : ℝ) ≤ 2)]
    rw [div_le_iff₀ hP0]
    nlinarith
  have hrows : D.rows ⊆ sieveIdeals (span {72}) (2 * B) := fun a ha => (D.mem_rows ha).2.2.2
  have hO : ∀ o ∈ O, o.1 ≠ ⊥ ∧ o.2 ≠ ⊥ := fun o ho => by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp ho
    exact ⟨ne_bot_of_mem_idealDivisors (mul_ne_zero sixRad_ne_bot hg0) h1,
      ne_bot_of_mem_idealDivisors sixRad_ne_bot h2⟩
  have hτb : ∀ o ∈ O, ∀ a ∈ D.rows, ∀ k l : ℕ, ∀ d₁ ∈ divisorBlock ((2 : ℝ) ^ k),
      ∀ d₂ ∈ divisorBlock ((2 : ℝ) ^ l), ‖τ o a (d₁ * d₂)‖ ≤ t o k l := by
    intro o ho a ha k l d₁ hd₁ d₂ hd₂
    obtain ⟨k1, k2⟩ := norm_le_of_mem_divisorBlock hd₁
    obtain ⟨l1, l2⟩ := norm_le_of_mem_divisorBlock hd₂
    have hn : (absNorm (d₁ * d₂) : ℝ) = absNorm d₁ * absNorm d₂ := by
      rw [map_mul, Nat.cast_mul]
    have hlo : (2 : ℝ) ^ k * 2 ^ l ≤ absNorm (d₁ * d₂) := by
      rw [hn]; exact mul_le_mul k1 l1 (by positivity) (by positivity)
    have hhi : (absNorm (d₁ * d₂) : ℝ) < 4 * (2 ^ k * 2 ^ l) := by
      rw [hn]; nlinarith [mul_lt_mul'' k2 l2 (by positivity) (by positivity)]
    simp only [τ, t, BlockData.dualTau]
    by_cases hp : pred (D.dualV₀ o.1) (absNorm (d₁ * d₂))
    · have hp1 : D.dualV₀ o.1 / (5 * D.S) < 4 * (2 ^ k * 2 ^ l) := hp.1.trans hhi
      simp only [hp, hp1, ↓reduceIte]
      have h := norm_dualPrefactor_le (1 : ℂ) (M := M) hB
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (one_le_pow₀ one_le_two))
        (hO o ho).1 (hO o ho).2 (D.mem_rows ha).2.1 hlo
      simp only [norm_one, one_mul] at h
      simp only [one_mul]; exact h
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
      obtain ⟨w1, w2⟩ := errThree_weight hM0 hB hP0 (one_le_absNorm (hO o ho).1)
        hS (one_le_mul_of_one_le_of_one_le hD₁ hD₂) hbr
      exact cutoff_weight_le hCt hr.le (by positivity) (by positivity) (by positivity) hB hP
        hD₁ hD₂ w1 w2
    · rw [zero_mul, zero_mul]; exact hWt
  have hκ : ∀ b c, b ∈ sieveShell P → c ∈ sieveShell P → IsCoprime b c →
      reducedCoeff N g u z b ≠ 0 → reducedCoeff N g u z c ≠ 0 →
      D.err 2 b c = ∑ o ∈ O, ∑ a ∈ D.rows,
        resid (generator (o.1 * o.2)) b * resid (generator (o.1 * o.2)) c *
          ((familyEntry a b * familyEntry a c) *
            ∑ d ∈ idealDivisors (b * c), mu d * τ o a d *
              ∑ j ∈ J, sqTransform (dualWeight W) (Cs o a d j * (x b * x c))) := by
    intro b c hbS hcS hbc hb hc
    obtain ⟨hpair, -⟩ := isReducedPair_of_reducedCoeff hb hc hbc
    have hb0 : b ≠ ⊥ := (starred_of_mem_sieveShell hbS).2.1.1.1
    have hc0 : c ≠ ⊥ := (starred_of_mem_sieveShell hcS).2.1.1.1
    have h := D.dualSum_mul_eq quad hM0 hg0 hpair pred
      (fun V' => ∑ j ∈ J, sqTransform (dualWeight W) (V' * absNorm j))
    have e3 : D.err 2 b c = D.dualSum pred (fun V' =>
        V' * ∑ j ∈ J, sqTransform (dualWeight W) (V' * absNorm j)) b c := rfl
    rw [e3, h]
    refine Finset.sum_congr rfl fun o ho => Finset.sum_congr rfl fun a ha => ?_
    have ha0 : a ≠ ⊥ := (D.mem_rows ha).1.1.1
    have hs : ∑ d ∈ idealDivisors (b * c), mu d * D.dualTau pred
        (fun V' => ∑ j ∈ J, sqTransform (dualWeight W) (V' * absNorm j)) b c o.1 o.2 a d =
        ∑ d ∈ idealDivisors (b * c), mu d * τ o a d *
          ∑ j ∈ J, sqTransform (dualWeight W) (Cs o a d j * (x b * x c)) := by
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd0 : d ≠ ⊥ := ne_bot_of_mem_idealDivisors (mul_ne_zero hb0 hc0) hd
      have hT : ∑ j ∈ J, sqTransform (dualWeight W) (D.dualV b c o.1 o.2 a / absNorm d *
          absNorm j) = ∑ j ∈ J, sqTransform (dualWeight W) (Cs o a d j * (x b * x c)) := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have hj0 : j ≠ ⊥ := Finset.ne_of_mem_erase hj
        have hpos : 0 < Cv o a d j := by
          have h1 := absNorm_pos_real (hO o ho).1
          have h2 := absNorm_pos_real (mul_ne_zero (hO o ho).2 ha0)
          have h3 := absNorm_pos_real hj0
          have h4 := absNorm_pos_real hd0
          simp only [Cv]
          positivity
        have hCv : Cs o a d j = Cv o a d j := by simp only [Cs, hpos, ↓reduceIte]
        rw [hCv]
        congr 1
        simp only [BlockData.dualV, Nat.cast_mul, Cv, x]
        exact sqrt_div_mul_eq (Nj := absNorm j) (Nd := absNorm d) (by positivity)
          (by positivity) (by positivity) (by positivity) hM0.le hP0
      rw [mul_assoc, ← hT]
      congr 1
      simp only [τ, BlockData.dualTau]
      split_ifs with hp
      · ring
      · simp
    rw [hs]
  have key := hC₁ Lb hLb B hB N g u z hP D.rows hrows O
    (fun o => resid (generator (o.1 * o.2))) (fun o => resid (generator (o.1 * o.2))) τ t J Cs x
    (lam := 1) hWt hCs hx (fun o _ b _ => ⟨norm_resid_le _ _, norm_resid_le _ _⟩) hτb hWb hκ
  refine key.trans ?_
  set Z := localNormSq N g u z
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set Q := 2 * M * N
  have hcard := card_outer_le hτ hg0
  have hloss := losses_le hr.le hM hN hB (hi : B ≤ K) hKM hP
  have hSQ : D.S ^ 3 ≤ Q ^ (6 * δ) := by
    have e : D.S = Q ^ δ := rfl
    rw [e, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hQ (by push_cast; linarith)
  have hQ3 : ((Q ^ r) ^ 3 : ℝ) ≤ Q ^ ρ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hQ (by simp only [r]; push_cast; linarith)
  have hS0 : 0 ≤ D.S := by linarith
  have hL1 : 1 ≤ D.L := by
    have : 1 ≤ D.S ^ 2 := one_le_pow₀ hS
    simp only [BlockData.L]; linarith
  have hJ : (J.card : ℝ) ≤ K' * (100 * D.S ^ 2) := by
    calc (J.card : ℝ) ≤ (idealsLe D.L).card := by
          exact_mod_cast Finset.card_erase_le
      _ ≤ K₀ * D.L := hK₀ _ hL1
      _ ≤ K' * D.L := by gcongr; exact le_max_left _ _
      _ = _ := rfl
  have h2B : (2 * B) ^ α = ((2 : ℝ) ^ (i + 1)) ^ α := by rw [pow_succ, mul_comm]
  have hX : 3 * (20 * D.S * M / P * P) + 2 * (√(M / B) * (2 * B) ^ α) ≤
      60 * D.S * (M + P + √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α) := by
    rw [div_mul_cancel₀ _ hP0.ne', h2B]
    have hA : 0 ≤ √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α := by positivity
    nlinarith [mul_nonneg hS0 hP0.le, mul_nonneg (by linarith : 0 ≤ 60 * D.S - 2) hA]
  have hY : 0 ≤ M + P + √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α := by positivity
  have hYS : 0 ≤ 60 * D.S * (M + P + √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α) := by positivity
  calc C₁ * (2 * P + 1) ^ r * (O.card : ℝ) * (J.card : ℝ) * Wt * 1 ^ 2 * Z
      ≤ C₁ * (2 * P + 1) ^ r * (Cτ ^ 2 * s₀ * (absNorm g : ℝ) ^ r) * (K' * (100 * D.S ^ 2)) *
          (Ct * (4 * B * P) ^ r *
          (60 * D.S * (M + P + √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α))) * 1 ^ 2 * Z := by
        gcongr
        exact mul_le_mul_of_nonneg_left hX (by positivity)
    _ = C₁ * (Cτ ^ 2 * s₀) * Ct * (60 * (K' * 100)) *
          ((2 * P + 1) ^ r * (absNorm g : ℝ) ^ r * (4 * B * P) ^ r * D.S ^ 3) * Z *
          (M + P + √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α) := by ring
    _ ≤ C₁ * (Cτ ^ 2 * s₀) * Ct * (60 * (K' * 100)) * (4 ^ r * Q ^ ρ * Q ^ (6 * δ)) * Z *
          (M + P + √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α) := by
        have h := hloss.trans (mul_le_mul_of_nonneg_left hQ3 (by positivity))
        have h' := mul_le_mul h hSQ (by positivity) (by positivity)
        have h0 : 0 ≤ C₁ * (Cτ ^ 2 * s₀) * Ct * (60 * (K' * 100)) := by positivity
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h' h0) hZ) hY
    _ = _ := by ring

end Masullo.QRH.MeanSquare
