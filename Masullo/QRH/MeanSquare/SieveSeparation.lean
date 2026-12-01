import Masullo.QRH.MeanSquare.SieveMainTerm

/-!
# The divisor separation

For the divisor separation in [§4, (12a)](../../../docs/gl-sieve/report.md#eq-12a), take coprime reduced columns
`b, c` and a divisor `d' = d₁ d₂` with `d₁ ∣ b`, `d₂ ∣ c` in dyadic blocks `D_i ≤ N d_i < 2 D_i`.
The pair sum at each starred row `a`, summed in absolute value over the rows and the two divisor
blocks, costs `R^η √D H_D ‖v‖ ‖v'‖` with `H_D = [𝓛(2B, 2P/D₁) 𝓛(2B, 2P/D₂)]^{1/2}`
(`norm_divisor_separation_le`). The proof is Möbius over `r ∣ (b, c)`, Cauchy–Schwarz over
`(a, r, d₁, d₂)`, the substitution `b = d₁ x` with `χ_b(a) = χ_{d₁}(a) χ_x(a)`, and the
full-cutoff bound on the columns `N x ≤ 2P/D₁`.
-/

noncomputable section

open NumberField Ideal Finset UniqueFactorizationMonoid
open scoped ComplexConjugate

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

open Classical in
/-- The dyadic divisor block `D ≤ N d < 2 D`. -/
def divisorBlock (D : ℝ) : Finset (Ideal 𝓔) :=
  (idealsLe (2 * D)).filter fun d => D ≤ (absNorm d : ℝ) ∧ (absNorm d : ℝ) < 2 * D

open Classical in
/-- Möbius detection of coprimality for the pair sum with the divisor restrictions
`d₁ ∣ b`, `d₂ ∣ c`. -/
theorem sum_coprime_dvd_dvd_eq (S T : Finset (Ideal 𝓔)) (hS : ∀ b ∈ S, Squarefree b)
    (hT : ∀ b ∈ S, ∀ r, r ∣ b → r ∈ T) (d₁ d₂ : Ideal 𝓔) (x y : Ideal 𝓔 → ℂ) :
    ∑ p ∈ (S ×ˢ S).filter (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2),
        x p.1 * y p.2 =
      ∑ r ∈ T, mu r * ((∑ b ∈ S.filter (fun b => d₁ ∣ b ∧ r ∣ b), x b) *
        ∑ c ∈ S.filter (fun c => d₂ ∣ c ∧ r ∣ c), y c) := by
  set x' : Ideal 𝓔 → ℂ := fun b => if d₁ ∣ b then x b else 0 with hx'
  set y' : Ideal 𝓔 → ℂ := fun b => if d₂ ∣ b then y b else 0 with hy'
  have hx : ∀ r, ∑ b ∈ S.filter (fun b => d₁ ∣ b ∧ r ∣ b), x b =
      ∑ b ∈ S.filter (r ∣ ·), x' b := by
    intro r
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [x']
    by_cases h1 : d₁ ∣ b <;> by_cases h2 : r ∣ b <;> simp [h1, h2]
  have hy : ∀ r, ∑ b ∈ S.filter (fun b => d₂ ∣ b ∧ r ∣ b), y b =
      ∑ b ∈ S.filter (r ∣ ·), y' b := by
    intro r
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [y']
    by_cases h1 : d₂ ∣ b <;> by_cases h2 : r ∣ b <;> simp [h1, h2]
  have hl : ∑ p ∈ (S ×ˢ S).filter (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2),
        x p.1 * y p.2 =
      ∑ p ∈ (S ×ˢ S).filter (fun p => IsCoprime p.1 p.2), x' p.1 * y' p.2 := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [x', y']
    by_cases h1 : IsCoprime p.1 p.2 <;> by_cases h2 : d₁ ∣ p.1 <;> by_cases h3 : d₂ ∣ p.2 <;>
      simp [h1, h2, h3]
  rw [hl]
  simp only [hx, hy]
  have h1 : ∀ p ∈ S ×ˢ S, (if IsCoprime p.1 p.2 then x' p.1 * y' p.2 else 0) =
      ∑ r ∈ T, (if r ∣ p.1 ∧ r ∣ p.2 then mu r * (x' p.1 * y' p.2) else 0) := by
    intro p hp
    rw [Finset.mem_product] at hp
    have := sum_mu_dvd_dvd (hS p.2 hp.2) (T := T) (hT p.2 hp.2) (b := p.1)
    calc _ = (if IsCoprime p.1 p.2 then (1 : ℂ) else 0) * (x' p.1 * y' p.2) := by
          split_ifs <;> simp
      _ = _ := by
          rw [← this, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> simp
  rw [Finset.sum_filter, Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum, Finset.sum_product]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases h1 : r ∣ b <;> by_cases h2 : r ∣ c <;> simp [h1, h2]

open Classical in
private lemma sum_filter_dvd_reindex {M : Type*} [AddCommMonoid M] {P D : ℝ} (hP : 0 ≤ P)
    (hD : 1 ≤ D) {d : Ideal 𝓔} (hdD : D ≤ absNorm d) (r : Ideal 𝓔) (f : Ideal 𝓔 → M) :
    ∑ b ∈ (sieveShell P).filter (fun b => d ∣ b ∧ r ∣ b), f b =
      ∑ x ∈ sieveIdeals (span {72}) (2 * P / D),
        if d * x ∈ sieveShell P ∧ r ∣ d * x then f (d * x) else 0 := by
  have hd : d ≠ ⊥ := by
    rintro rfl
    simp at hdD
    linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hdpos : (0 : ℝ) < absNorm d := lt_of_lt_of_le hD0 hdD
  rw [← Finset.sum_filter, ← Finset.sum_image (g := (d * ·))
    (fun x _ y _ h => mul_left_cancel₀ hd h)]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hb, ⟨x, rfl⟩, hr⟩
    refine ⟨x, ⟨?_, hb, hr⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := (mem_sieveShell hP).mp hb
    rw [mem_sieveIdeals (by positivity)]
    refine ⟨?_, h3.squarefree_of_dvd (dvd_mul_left _ _),
      h4.of_isCoprime_of_dvd_left (dvd_mul_left _ _)⟩
    rw [le_div_iff₀ hD0]
    rw [map_mul, Nat.cast_mul] at h2
    have : (0 : ℝ) ≤ absNorm x := Nat.cast_nonneg _
    nlinarith
  · rintro ⟨x, ⟨-, hb, hr⟩, rfl⟩
    exact ⟨hb, dvd_mul_right _ _, hr⟩

open Classical in
private lemma sum_norm_sq_le_block {Lb B P D : ℝ} (hP : 0 ≤ P) (hD : 1 ≤ D)
    (hLb : SieveBound (sieveIdeals (span {72}) (2 * B)) (sieveIdeals (span {72}) (2 * P / D))
      familyEntry Lb) {rows : Finset (Ideal 𝓔)}
    (hrows : rows ⊆ sieveIdeals (span {72}) (2 * B)) {d : Ideal 𝓔} (hdD : D ≤ absNorm d)
    (r : Ideal 𝓔) (v : Ideal 𝓔 → ℂ) :
    ∑ a ∈ rows, ‖∑ b ∈ (sieveShell P).filter (fun b => d ∣ b ∧ r ∣ b), v b * familyEntry a b‖ ^ 2 ≤
      Lb * ∑ b ∈ (sieveShell P).filter (fun b => d ∣ b ∧ r ∣ b), ‖v b‖ ^ 2 := by
  set cols := sieveIdeals (span {72} : Ideal 𝓔) (2 * P / D)
  set z : Ideal 𝓔 → ℂ := fun x => if d * x ∈ sieveShell P ∧ r ∣ d * x then v (d * x) else 0
    with hz
  have h1 : ∀ a ∈ rows, ‖∑ b ∈ (sieveShell P).filter (fun b => d ∣ b ∧ r ∣ b),
      v b * familyEntry a b‖ ≤ ‖∑ x ∈ cols, z x * familyEntry a x‖ := by
    intro a ha
    have haS := starred_of_mem_sieveIdeals' (hrows ha)
    rw [sum_filter_dvd_reindex hP hD hdD r (fun b => v b * familyEntry a b)]
    have : ∑ x ∈ cols, (if d * x ∈ sieveShell P ∧ r ∣ d * x then v (d * x) * familyEntry a (d * x)
        else 0) = familyEntry a d * ∑ x ∈ cols, z x * familyEntry a x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : d * x ∈ sieveShell P ∧ r ∣ d * x
      · have hst := (starred_of_mem_sieveShell h.1).2.1
        have hd' := starred_of_dvd hst (dvd_mul_right d x)
        have hx' := starred_of_dvd hst (dvd_mul_left x d)
        have hm : familyEntry a (d * x) = familyEntry a d * familyEntry a x :=
          eisensteinQuadraticCharacter_mul hd'.1 hx'.1 haS.1
        simp only [h, and_self, ite_true, hz, hm]
        ring
      · simp [h, hz]
    rw [this, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (norm_familyEntry_le _ _)
  have h2 : ∑ b ∈ (sieveShell P).filter (fun b => d ∣ b ∧ r ∣ b), ‖v b‖ ^ 2 =
      ∑ x ∈ cols, ‖z x‖ ^ 2 := by
    rw [sum_filter_dvd_reindex hP hD hdD r (fun b => ‖v b‖ ^ 2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : d * x ∈ sieveShell P ∧ r ∣ d * x <;> simp [h, hz]
  rw [h2]
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) ((hLb.restrict hrows subset_rfl) z)
  exact pow_le_pow_left₀ (norm_nonneg _) (h1 a ha) 2

open Classical in
private lemma sum_dvd_pair {Δ T : Finset (Ideal 𝓔)} (b : Ideal 𝓔) (c : ℝ) :
    ∑ d ∈ Δ, ∑ r ∈ T, (if d ∣ b ∧ r ∣ b then c else 0) =
      ((Δ.filter (· ∣ b)).card : ℝ) * (T.filter (· ∣ b)).card * c := by
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h1 : d ∣ b <;> by_cases h2 : r ∣ b <;> simp [h1, h2]

open Classical in
private lemma sum_sum_filter_le (Δ T S : Finset (Ideal 𝓔)) (hS : ∀ b ∈ S, b ≠ ⊥)
    (f : Ideal 𝓔 → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ d ∈ Δ, ∑ r ∈ T, ∑ b ∈ S.filter (fun b => d ∣ b ∧ r ∣ b), f b ≤
      ∑ b ∈ S, ((idealDivisors b).card : ℝ) ^ 2 * f b := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r _ => rfl,
    Finset.sum_congr rfl fun d _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [sum_dvd_pair]
  have h1 : ((Δ.filter (· ∣ b)).card : ℝ) ≤ (idealDivisors b).card := by
    refine Nat.cast_le.mpr (Finset.card_le_card fun d hd => ?_)
    exact (mem_idealDivisors (hS b hb)).mpr (Finset.mem_filter.mp hd).2
  have h2 : ((T.filter (· ∣ b)).card : ℝ) ≤ (idealDivisors b).card := by
    refine Nat.cast_le.mpr (Finset.card_le_card fun d hd => ?_)
    exact (mem_idealDivisors (hS b hb)).mpr (Finset.mem_filter.mp hd).2
  have := mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [← sq] at this
  exact mul_le_mul_of_nonneg_right this (hf b)

open Classical in
/-- The row mean square of a divisor-restricted column sum, summed over the divisor block and
the common divisors `r`: the full-cutoff bound on the columns `N x ≤ 2P/D₁` and the divisor
multiplicity `(2P+1)^η`. -/
theorem exists_row_meanSquare_le {η : ℝ} (hη : 0 < η) : ∃ C ≥ (0 : ℝ),
    ∀ Lb : ℝ → ℝ → ℝ, IsCutoffBound Lb →
    ∀ B P D₁ : ℝ, 1 ≤ B → 1 ≤ D₁ → D₁ ≤ 2 * P →
    ∀ rows : Finset (Ideal 𝓔), rows ⊆ sieveIdeals (span {72}) (2 * B) →
    ∀ v : Ideal 𝓔 → ℂ,
      ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock D₁, ∑ r ∈ idealsLe (2 * P),
        ‖∑ b ∈ (sieveShell P).filter (fun b => d₁ ∣ b ∧ r ∣ b), v b * familyEntry a b‖ ^ 2 ≤
      C * (2 * P + 1) ^ η * Lb (2 * B) (2 * P / D₁) * ∑ b ∈ sieveShell P, ‖v b‖ ^ 2 := by
  obtain ⟨Cτ, hCτ, hτ⟩ := card_idealDivisors_le (show 0 < η / 2 by positivity)
  refine ⟨Cτ ^ 2, by positivity, fun Lb hLb B P D₁ hB hD₁ hDP rows hrows v => ?_⟩
  have hP : 0 ≤ P := by linarith
  have hD0 : (0 : ℝ) < D₁ := by linarith
  have h2P : 1 ≤ 2 * P / D₁ := by rw [le_div_iff₀ hD0]; linarith
  obtain ⟨hL0, hSB⟩ := hLb (2 * B) (2 * P / D₁) (by linarith) h2P
  set S := sieveShell P
  have hτb : ∀ b ∈ S, ((idealDivisors b).card : ℝ) ^ 2 ≤ Cτ ^ 2 * (2 * P + 1) ^ η := by
    intro b hb
    obtain ⟨-, hst, -, hle⟩ := starred_of_mem_sieveShell hb
    have h1 := hτ b hst.1.1
    have h3 : (absNorm b : ℝ) ^ (η / 2) ≤ (2 * P + 1) ^ (η / 2) :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (by linarith) (by positivity)
    have h4 := h1.trans (mul_le_mul_of_nonneg_left h3 hCτ)
    have h5 : ((2 * P + 1) ^ (η / 2)) ^ 2 = (2 * P + 1) ^ η := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      push_cast
      ring
    calc _ ≤ (Cτ * (2 * P + 1) ^ (η / 2)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h4 2
      _ = _ := by rw [mul_pow, h5]
  have hdD : ∀ d ∈ divisorBlock D₁, D₁ ≤ (absNorm d : ℝ) := fun d hd =>
    (Finset.mem_filter.mp hd).2.1
  calc ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock D₁, ∑ r ∈ idealsLe (2 * P),
        ‖∑ b ∈ S.filter (fun b => d₁ ∣ b ∧ r ∣ b), v b * familyEntry a b‖ ^ 2
      = ∑ d₁ ∈ divisorBlock D₁, ∑ r ∈ idealsLe (2 * P), ∑ a ∈ rows,
        ‖∑ b ∈ S.filter (fun b => d₁ ∣ b ∧ r ∣ b), v b * familyEntry a b‖ ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ ≤ ∑ d₁ ∈ divisorBlock D₁, ∑ r ∈ idealsLe (2 * P),
        Lb (2 * B) (2 * P / D₁) * ∑ b ∈ S.filter (fun b => d₁ ∣ b ∧ r ∣ b), ‖v b‖ ^ 2 :=
        Finset.sum_le_sum fun d hd => Finset.sum_le_sum fun r _ =>
          sum_norm_sq_le_block hP hD₁ hSB hrows (hdD d hd) r v
    _ = Lb (2 * B) (2 * P / D₁) * ∑ d₁ ∈ divisorBlock D₁, ∑ r ∈ idealsLe (2 * P),
        ∑ b ∈ S.filter (fun b => d₁ ∣ b ∧ r ∣ b), ‖v b‖ ^ 2 := by
        simp only [← Finset.mul_sum]
    _ ≤ Lb (2 * B) (2 * P / D₁) * ∑ b ∈ S, ((idealDivisors b).card : ℝ) ^ 2 * ‖v b‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (sum_sum_filter_le _ _ _
          (fun b hb => (starred_of_mem_sieveShell hb).2.1.1.1) (fun b => ‖v b‖ ^ 2)
          fun b => by positivity) hL0
    _ ≤ Lb (2 * B) (2 * P / D₁) * ∑ b ∈ S, Cτ ^ 2 * (2 * P + 1) ^ η * ‖v b‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b hb =>
          mul_le_mul_of_nonneg_right (hτb b hb) (by positivity)) hL0
    _ = _ := by rw [← Finset.mul_sum]; ring

private lemma sum4_mul_le {ι₁ ι₂ ι₃ ι₄ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (s₃ : Finset ι₃) (s₄ : Finset ι₄) (f g : ι₁ → ι₂ → ι₃ → ι₄ → ℝ) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, f a b c d * g a b c d ≤
      √(∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, f a b c d ^ 2) *
        √(∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, g a b c d ^ 2) := by
  have := Real.sum_mul_le_sqrt_mul_sqrt (s₁ ×ˢ s₂ ×ˢ s₃ ×ˢ s₄)
    (fun q => f q.1 q.2.1 q.2.2.1 q.2.2.2) (fun q => g q.1 q.2.1 q.2.2.1 q.2.2.2)
  simpa only [Finset.sum_product] using this

private lemma card_divisorBlock_le {K D : ℝ} (hK : ∀ x : ℝ, 1 ≤ x → ((idealsLe x).card : ℝ) ≤ K * x)
    (hD : 1 ≤ D) : ((divisorBlock D).card : ℝ) ≤ max K 0 * (2 * D) := by
  classical
  have h1 : (divisorBlock D).card ≤ (idealsLe (2 * D)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  calc _ ≤ ((idealsLe (2 * D)).card : ℝ) := Nat.cast_le.mpr h1
    _ ≤ K * (2 * D) := hK _ (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)

open Classical in
/-- Divisor separation in the proof of [§4, (12a)](../../../docs/gl-sieve/report.md#eq-12a). -/
theorem exists_divisor_separation {η : ℝ} (hη : 0 < η) : ∃ C ≥ (0 : ℝ),
    ∀ Lb : ℝ → ℝ → ℝ, IsCutoffBound Lb →
    ∀ B P D₁ D₂ : ℝ, 1 ≤ B → 1 ≤ D₁ → D₁ ≤ 2 * P → 1 ≤ D₂ → D₂ ≤ 2 * P →
    ∀ rows : Finset (Ideal 𝓔), rows ⊆ sieveIdeals (span {72}) (2 * B) →
    ∀ v v' : Ideal 𝓔 → ℂ,
      ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock D₁, ∑ d₂ ∈ divisorBlock D₂,
        ‖∑ p ∈ (sieveShell P ×ˢ sieveShell P).filter
            (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2),
          v p.1 * v' p.2 * (familyEntry a p.1 * familyEntry a p.2)‖ ≤
        C * (2 * P + 1) ^ η * √(D₁ * D₂) *
          √(Lb (2 * B) (2 * P / D₁) * Lb (2 * B) (2 * P / D₂)) *
          √(∑ b ∈ sieveShell P, ‖v b‖ ^ 2) * √(∑ c ∈ sieveShell P, ‖v' c‖ ^ 2) := by
  obtain ⟨C₁, hC₁, hrow⟩ := exists_row_meanSquare_le hη
  obtain ⟨K, hK⟩ := exists_card_idealsLe_le
  set K' := max K 0 with hK'
  have hK'0 : 0 ≤ K' := le_max_right _ _
  refine ⟨2 * K' * C₁, by positivity, fun Lb hLb B P D₁ D₂ hB hD₁ hD₁P hD₂ hD₂P rows hrows v v' =>
    ?_⟩
  have hP : 0 ≤ P := by linarith
  set S := sieveShell P with hSdef
  set T := idealsLe (2 * P) with hTdef
  have hS : ∀ b ∈ S, Squarefree b := fun b hb => (starred_of_mem_sieveShell hb).2.1.2
  have hT : ∀ b ∈ S, ∀ r, r ∣ b → r ∈ T := by
    intro b hb r hr
    have hb' := starred_of_mem_sieveShell hb
    rw [hTdef, mem_idealsLe (by positivity)]
    exact le_trans (by exact_mod_cast absNorm_le_of_dvd hb'.2.1.1.1 hr) hb'.2.2.2
  set X : Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → ℂ := fun a d r =>
    ∑ b ∈ S.filter (fun b => d ∣ b ∧ r ∣ b), v b * familyEntry a b with hX
  set Y : Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → ℂ := fun a d r =>
    ∑ b ∈ S.filter (fun b => d ∣ b ∧ r ∣ b), v' b * familyEntry a b with hY
  have step1 : ∀ a d₁ d₂, ‖∑ p ∈ (S ×ˢ S).filter
            (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2),
          v p.1 * v' p.2 * (familyEntry a p.1 * familyEntry a p.2)‖ ≤
        ∑ r ∈ T, ‖X a d₁ r‖ * ‖Y a d₂ r‖ := by
    intro a d₁ d₂
    have := sum_coprime_dvd_dvd_eq S T hS hT d₁ d₂ (fun b => v b * familyEntry a b)
      (fun c => v' c * familyEntry a c)
    rw [Finset.sum_congr rfl fun p _ => (by ring : v p.1 * v' p.2 *
      (familyEntry a p.1 * familyEntry a p.2) = (v p.1 * familyEntry a p.1) *
        (v' p.2 * familyEntry a p.2)), this]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_left (by positivity) (norm_mu_le r)
  have step2 := (Finset.sum_le_sum fun a (_ : a ∈ rows) => Finset.sum_le_sum fun d₁ (_ :
    d₁ ∈ divisorBlock D₁) => Finset.sum_le_sum fun d₂ (_ : d₂ ∈ divisorBlock D₂) =>
      step1 a d₁ d₂).trans
    (sum4_mul_le rows (divisorBlock D₁) (divisorBlock D₂) T
      (fun a d₁ d₂ r => ‖X a d₁ r‖) (fun a d₁ d₂ r => ‖Y a d₂ r‖))
  set V := ∑ b ∈ S, ‖v b‖ ^ 2 with hV
  set V' := ∑ b ∈ S, ‖v' b‖ ^ 2 with hV'
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => by positivity
  have hV'0 : 0 ≤ V' := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨hL₁0, -⟩ := hLb (2 * B) (2 * P / D₁) (by linarith)
    (by rw [le_div_iff₀ (by linarith)]; linarith)
  obtain ⟨hL₂0, -⟩ := hLb (2 * B) (2 * P / D₂) (by linarith)
    (by rw [le_div_iff₀ (by linarith)]; linarith)
  set L₁ := Lb (2 * B) (2 * P / D₁)
  set L₂ := Lb (2 * B) (2 * P / D₂)
  set E := C₁ * (2 * P + 1) ^ η with hE
  have hE0 : 0 ≤ E := by positivity
  have hA : ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock D₁, ∑ r ∈ T, ‖X a d₁ r‖ ^ 2 ≤ E * L₁ * V := by
    have := hrow Lb hLb B P D₁ hB hD₁ hD₁P rows hrows v
    rw [hE]
    exact this
  have hB' : ∑ a ∈ rows, ∑ d₂ ∈ divisorBlock D₂, ∑ r ∈ T, ‖Y a d₂ r‖ ^ 2 ≤ E * L₂ * V' := by
    have := hrow Lb hLb B P D₂ hB hD₂ hD₂P rows hrows v'
    rw [hE]
    exact this
  have hc₁ := card_divisorBlock_le hK hD₁
  have hc₂ := card_divisorBlock_le hK hD₂
  have hA0 : 0 ≤ ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock D₁, ∑ r ∈ T, ‖X a d₁ r‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      positivity
  have hB0 : 0 ≤ ∑ a ∈ rows, ∑ d₂ ∈ divisorBlock D₂, ∑ r ∈ T, ‖Y a d₂ r‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      positivity
  have hXsum : ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock D₁, ∑ d₂ ∈ divisorBlock D₂, ∑ r ∈ T,
      ‖X a d₁ r‖ ^ 2 ≤ (2 * K' * D₂) * (E * L₁ * V) := by
    have : ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock D₁, ∑ d₂ ∈ divisorBlock D₂, ∑ r ∈ T,
        ‖X a d₁ r‖ ^ 2 = ((divisorBlock D₂).card : ℝ) *
          ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock D₁, ∑ r ∈ T, ‖X a d₁ r‖ ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [this]
    calc _ ≤ (max K 0 * (2 * D₂)) * (E * L₁ * V) :=
          mul_le_mul hc₂ hA hA0 (by positivity)
      _ = _ := by rw [← hK']; ring
  have hYsum : ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock D₁, ∑ d₂ ∈ divisorBlock D₂, ∑ r ∈ T,
      ‖Y a d₂ r‖ ^ 2 ≤ (2 * K' * D₁) * (E * L₂ * V') := by
    have : ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock D₁, ∑ d₂ ∈ divisorBlock D₂, ∑ r ∈ T,
        ‖Y a d₂ r‖ ^ 2 = ((divisorBlock D₁).card : ℝ) *
          ∑ a ∈ rows, ∑ d₂ ∈ divisorBlock D₂, ∑ r ∈ T, ‖Y a d₂ r‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [this]
    calc _ ≤ (max K 0 * (2 * D₁)) * (E * L₂ * V') :=
          mul_le_mul hc₁ hB' hB0 (by positivity)
      _ = _ := by rw [← hK']; ring
  have hD₁0 : (0 : ℝ) ≤ D₁ := by linarith
  have hD₂0 : (0 : ℝ) ≤ D₂ := by linarith
  refine step2.trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt hXsum) (Real.sqrt_le_sqrt hYsum) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_mul (by positivity)]
  have e : (2 * K' * D₂) * (E * L₁ * V) * ((2 * K' * D₁) * (E * L₂ * V')) =
      (2 * K' * E) ^ 2 * (D₁ * D₂) * (L₁ * L₂) * V * V' := by ring
  rw [e, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * K' * E) ^ 2 * (D₁ * D₂) * (L₁ * L₂) * V),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * K' * E) ^ 2 * (D₁ * D₂) * (L₁ * L₂)),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * K' * E) ^ 2 * (D₁ * D₂)),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * K' * E) ^ 2), Real.sqrt_sq (by positivity)]
  rw [hE]
  ring

end Masullo.QRH.MeanSquare
