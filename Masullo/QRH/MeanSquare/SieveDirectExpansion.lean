import Masullo.QRH.MeanSquare.SieveExpansion
import Masullo.QRH.MeanSquare.SieveCoprimeSum
import Masullo.QRH.MeanSquare.SieveSquareDecomp

/-!
# The direct expansion

The short row sum on a supported pair is `Σ_{a₂} Ψ(a₂) · coprimeSum (directWeight W) …`, with
`a = a₂ v²` and `a₂` ranging over the starred rows (`shortRowSum_eq`). Each coprime sum is
expanded by `exists_coprimeSum_sub_cutExpansion_le`, and the cut expansions are the direct terms
`T' - E₄ + E₅` of the blocks (`directBlock_eq`).
-/

noncomputable section

open NumberField Ideal Finset
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

lemma sieveWeight_zero {W : 𝓢(ℝ, ℂ)} (hW : IsSieveWeight W) : W 0 = 0 := by
  by_contra h
  have := (hW.2.2.2 0 h).1
  norm_num at this

lemma directWeight_scaled (W : 𝓢(ℝ, ℂ)) {M x : ℝ} (hM : 0 < M) (hx : 0 < x) (y : ℝ) :
    directWeight W (y / √(M / x)) = W (x * y ^ 2 / M) := by
  rw [directWeight_apply, div_pow, Real.sq_sqrt (by positivity)]
  congr 1
  field_simp

lemma goodOddPart_mul_sq {a v : Ideal 𝓔} (ha : Starred a) (hv : v ≠ ⊥) :
    goodOddPart (a * v ^ 2) = a := by
  have ht : SquareTriple ((⊤ : Ideal 𝓔), a, v) := ⟨Ideal.dvd_iff_le.mpr le_top, ha, hv⟩
  have := goodOddPart_squareTriple ht
  simpa using this

lemma mem_sieveIdeals_of_starred {a : Ideal 𝓔} (ha : Starred a) {K : ℝ}
    (hK : (absNorm a : ℝ) ≤ K) : a ∈ sieveIdeals (span {72}) K :=
  sieveIdeals_six_subset_seventyTwo (mem_sieveIdeals'.mpr ⟨hK, ha.2, ha.1.2⟩)

lemma one_le_absNorm_real {a : Ideal 𝓔} (ha : a ≠ ⊥) : (1 : ℝ) ≤ absNorm a := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (by rwa [Ne, absNorm_eq_zero_iff])

open Classical in
/-- The short row sum as a sum over `a₂` of coprime ideal sums. -/
theorem shortRowSum_eq (quad : DeloupTuraevTheorem1) {W : 𝓢(ℝ, ℂ)} (hW : IsSieveWeight W)
    {M K : ℝ} (hM : 0 < M) {g b c : Ideal 𝓔} (hbc : IsReducedPair b c) :
    shortRowSum W M K g b c =
      ∑ a₂ ∈ (sieveIdeals (span {72}) K).filter (fun a => IsCoprime a g),
        eisensteinQuadraticCharacter (b * c) a₂ *
          coprimeSum (directWeight W) (sixRad * g * (b * c)) (√(M / absNorm a₂)) := by
  set T := (sieveIdeals (span {72}) K).filter (fun a => IsCoprime a g) with hT
  set Vs := (idealsLe (3 * M)).filter (fun v => v ≠ ⊥) with hVs
  set m := sixRad * g * (b * c) with hm
  set Ψ := eisensteinQuadraticCharacter (b * c) with hΨ
  have hM3 : 0 ≤ 3 * M := by positivity
  have hinner : ∀ a₂ ∈ T, coprimeSum (directWeight W) m (√(M / absNorm a₂)) =
      ∑ v ∈ Vs, if IsCoprime v m then directWeight W (absNorm v / √(M / absNorm a₂)) else 0 := by
    intro a₂ ha₂
    have ha₂0 : a₂ ≠ ⊥ := (starred_of_mem_sieveIdeals' (Finset.mem_filter.mp ha₂).1).1.1
    have hN := one_le_absNorm_real ha₂0
    unfold coprimeSum
    rw [tsum_eq_sum (s := (idealsLe (3 * M)).subtype (· ≠ ⊥))]
    · exact Finset.sum_subtype_eq_sum_filter (fun v : Ideal 𝓔 =>
        if IsCoprime v m then directWeight W (absNorm v / √(M / absNorm a₂)) else 0)
    · intro v hv
      split_ifs with hc
      · by_contra hne
        rw [directWeight_scaled W hM (by linarith)] at hne
        have h2 := (hW.2.2.2 _ hne).2
        have hv1 := one_le_absNorm_real v.2
        rw [div_lt_iff₀ hM] at h2
        apply hv
        rw [Finset.mem_subtype, mem_idealsLe hM3]
        nlinarith
      · rfl
  rw [Finset.sum_congr rfl fun a₂ ha₂ => by rw [hinner a₂ ha₂, Finset.mul_sum],
    ← Finset.sum_product']
  symm
  have hval : ∀ a₂ ∈ T, ∀ v ∈ Vs, IsCoprime v m →
      Ψ a₂ * directWeight W (absNorm v / √(M / absNorm a₂)) =
        W (absNorm (a₂ * v ^ 2) / M) * Ψ (a₂ * v ^ 2) := by
    intro a₂ ha₂ v hv hcop
    have ha₂0 : a₂ ≠ ⊥ := (starred_of_mem_sieveIdeals' (Finset.mem_filter.mp ha₂).1).1.1
    have hv0 : v ≠ ⊥ := (Finset.mem_filter.mp hv).2
    have hN := one_le_absNorm_real ha₂0
    have hc : IsCoprime v (b * c) := hcop.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
    have hsq : Ψ v ^ 2 = 1 := by
      have := pairCharacter_sq_eq_ite quad hbc hv0
      simpa only [hc, ↓reduceIte] using this
    rw [directWeight_scaled W hM (by linarith)]
    simp only [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow, hsq]
    ring_nf
  have hunpack : ∀ p : Ideal 𝓔 × Ideal 𝓔,
      (Ψ p.1 * if IsCoprime p.2 m then directWeight W (absNorm p.2 / √(M / absNorm p.1))
        else 0) ≠ 0 →
      IsCoprime p.2 m ∧ directWeight W (absNorm p.2 / √(M / absNorm p.1)) ≠ 0 := by
    intro p hne
    have h2 := right_ne_zero_of_mul hne
    by_cases hc : IsCoprime p.2 m
    · simp only [hc, ↓reduceIte] at h2
      exact ⟨hc, h2⟩
    · simp only [hc, ↓reduceIte] at h2
      exact absurd rfl h2
  have hsqt : ∀ {a₂ v : Ideal 𝓔}, Starred a₂ → v ≠ ⊥ →
      SquareTriple ((⊤ : Ideal 𝓔), a₂, v) := fun ha hv => ⟨Ideal.dvd_iff_le.mpr le_top, ha, hv⟩
  refine Finset.sum_bij_ne_zero (fun p _ _ => p.1 * p.2 ^ 2) ?_ ?_ ?_ ?_
  · intro p hp hne
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    beta_reduce at hne
    obtain ⟨hc, h2⟩ := hunpack p hne
    obtain ⟨ha₂, hcg⟩ := Finset.mem_filter.mp hp1
    obtain ⟨hv, hv0⟩ := Finset.mem_filter.mp hp2
    have hs := starred_of_mem_sieveIdeals' ha₂
    have hle := (mem_sieveIdeals'.mp ha₂).1
    have hN := one_le_absNorm_real hs.1.1
    rw [directWeight_scaled W hM (by linarith)] at h2
    have h3 := (hW.2.2.2 _ h2).2
    rw [div_lt_iff₀ hM] at h3
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
    · rw [mem_idealsLe hM3]
      simp only [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow]
      nlinarith
    · exact ((isCoprime_sixRad hs.1).mul_right hcg).mul_left
        ((hc.of_isCoprime_of_dvd_right (dvd_mul_right _ _)).pow_left)
    · rw [sqfreeNorm, goodOddPart_mul_sq hs hv0]
      exact hle
  · intro p hp hne q hq hne' h
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    have hs := starred_of_mem_sieveIdeals' (Finset.mem_filter.mp hp1).1
    have hs' := starred_of_mem_sieveIdeals' (Finset.mem_filter.mp hq1).1
    have := squareTriple_unique (hsqt hs (Finset.mem_filter.mp hp2).2)
      (hsqt hs' (Finset.mem_filter.mp hq2).2) (by simpa using h)
    exact Prod.ext (congrArg (fun t => t.2.1) this) (congrArg (fun t => t.2.2) this)
  · intro a ha hne
    obtain ⟨ha1, hcop, hle⟩ := Finset.mem_filter.mp ha
    have hW0 := left_ne_zero_of_mul hne
    have ha0 : a ≠ ⊥ := by
      rintro rfl
      apply hW0
      simp [sieveWeight_zero hW]
    have haway : AwayFromSix a :=
      awayFromSix_iff.mpr ⟨ha0, hcop.of_isCoprime_of_dvd_right (dvd_mul_right _ _)⟩
    obtain ⟨t, ht, hgt, hat⟩ := exists_squareTriple_goodOddPart ha0
    obtain ⟨h1, hv⟩ := squareTriple_of_away ht (by rw [← hat]; exact haway)
    have hat' : a = t.2.1 * t.2.2 ^ 2 := by rw [hat, h1, top_mul]
    have hdvd : t.2.1 ∣ a := ⟨t.2.2 ^ 2, hat'⟩
    have hvdvd : t.2.2 ^ 2 ∣ a := ⟨t.2.1, by rw [hat', mul_comm]⟩
    have hK : (absNorm t.2.1 : ℝ) ≤ K := by
      have := hle
      rwa [sqfreeNorm, ← hgt] at this
    have hmemT : t.2.1 ∈ T := Finset.mem_filter.mpr
      ⟨mem_sieveIdeals_of_starred ht.2.1 hK,
        (hcop.of_isCoprime_of_dvd_left hdvd).of_isCoprime_of_dvd_right (dvd_mul_left _ _)⟩
    have hN1 := one_le_absNorm_real ht.2.1.1.1
    have hN2 := one_le_absNorm_real ht.2.2
    have ha3 : (absNorm a : ℝ) ≤ 3 * M := (mem_idealsLe hM3).mp ha1
    have hNa : (absNorm a : ℝ) = absNorm t.2.1 * (absNorm t.2.2 : ℝ) ^ 2 := by
      rw [hat']; simp only [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow]
    have hmemV : t.2.2 ∈ Vs := Finset.mem_filter.mpr
      ⟨(mem_idealsLe hM3).mpr (by nlinarith), ht.2.2⟩
    have hcop2 : IsCoprime t.2.2 (sixRad * g) :=
      (IsCoprime.pow_left_iff two_pos).mp (hcop.of_isCoprime_of_dvd_left hvdvd)
    have hcop3 : IsCoprime t.2.2 (b * c) := by
      by_contra hc
      have hsq := pairCharacter_sq_eq_ite quad hbc ht.2.2
      simp only [hc, ↓reduceIte] at hsq
      apply (right_ne_zero_of_mul hne)
      rw [hat', map_mul, map_pow, pow_eq_zero_iff (two_ne_zero) |>.mp hsq, zero_pow two_ne_zero,
        mul_zero]
    have hcopm : IsCoprime t.2.2 m := hcop2.mul_right hcop3
    have hf := hval _ hmemT _ hmemV hcopm
    rw [← hat'] at hf
    refine ⟨(t.2.1, t.2.2), Finset.mem_product.mpr ⟨hmemT, hmemV⟩, ?_, hat'.symm⟩
    simp only [hcopm, ↓reduceIte]
    rw [hf]
    exact hne
  · intro p hp hne
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
    beta_reduce at hne
    have hc := (hunpack p hne).1
    simp only [hc, ↓reduceIte]
    exact hval _ hp1 _ hp2 hc

open Classical in
/-- The direct terms of a block are the cut expansions of its coprime sums. -/
theorem directBlock_eq (D : BlockData) (hW0 : D.W 0 = 0) (b c : Ideal 𝓔) :
    D.mainDirect b c - D.errFour b c + D.errFive b c =
      ∑ a₂ ∈ D.rows.filter (fun a => IsCoprime a D.g),
        eisensteinQuadraticCharacter (b * c) a₂ *
          cutExpansion (directWeight D.W) (sixRad * D.g * (b * c)) (√(D.M / absNorm a₂))
            (D.A / (5 * D.S)) (2 * D.A * D.S) D.L := by
  simp only [BlockData.mainDirect, BlockData.errFour, BlockData.errFive, BlockData.directSum]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_sub, ← mul_add]
  congr 1
  have hdw0 : directWeight D.W 0 = 0 := by
    rw [directWeight_apply]
    simpa using hW0
  simp only [cutExpansion, Finset.sum_filter, hdw0, zero_div]
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [BlockData.nonzeroUpTo]
  by_cases h1 : 2 * D.A * D.S < (absNorm d : ℝ)
  · have h2 : ¬ (absNorm d : ℝ) ≤ 2 * D.A * D.S := not_le.mpr h1
    simp only [h1, h2, and_false, ↓reduceIte]
    ring
  · have h2 : (absNorm d : ℝ) ≤ 2 * D.A * D.S := not_lt.mp h1
    simp only [h1, h2, and_true, ↓reduceIte]
    split_ifs
    · ring
    · simp

/-- The cutoff hypotheses of `exists_coprimeSum_sub_cutExpansion_le` for a row of norm `n`
in the block `B ≤ n ≤ 2B`. -/
lemma cut_hyps {M B n S : ℝ} (hM : 0 < M) (hB : 0 < B) (hn1 : B ≤ n) (hn2 : n ≤ 2 * B)
    (hS : 1 ≤ S) :
    0 < √(M / n) ∧ 0 < √(M / B) / (5 * S) ∧ √(M / B) / (5 * S) * S ≤ √(M / n) ∧
      √(M / n) * S ≤ 2 * √(M / B) * S ∧ S * (2 * √(M / B) * S) ≤ 100 * S ^ 2 * √(M / n) := by
  have hn : 0 < n := hB.trans_le hn1
  have hA : 0 < √(M / B) := Real.sqrt_pos.mpr (by positivity)
  have hV : 0 < √(M / n) := Real.sqrt_pos.mpr (by positivity)
  have hV1 : √(M / B) / 5 ≤ √(M / n) := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, Real.sq_sqrt (by positivity)]
    calc M / B / 5 ^ 2 = M / (25 * B) := by field_simp; norm_num
      _ ≤ M / n := div_le_div_of_nonneg_left hM.le hn (by linarith)
  have hV2 : √(M / n) ≤ √(M / B) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hM.le hB hn1)
  have hS0 : 0 < S := by linarith
  refine ⟨hV, by positivity, ?_, ?_, ?_⟩
  · have : √(M / B) / (5 * S) * S = √(M / B) / 5 := by field_simp
    rw [this]; exact hV1
  · nlinarith
  · have : S * (2 * √(M / B) * S) = 2 * S ^ 2 * √(M / B) := by ring
    rw [this]
    nlinarith [sq_nonneg S, mul_pos hS0 hS0]

lemma norm_le_of_mem_sieveShell {X : ℝ} {a : Ideal 𝓔} (h : a ∈ sieveShell X) :
    (absNorm a : ℝ) ≤ 2 * X := by
  classical
  unfold sieveShell at h
  exact (mem_sieveIdeals'.mp (Finset.mem_filter.mp h).1).1

/-- Direct expansion of [§4, (11)](../../../docs/gl-sieve/report.md#eq-11) for the fixed-gcd sum. On this side the short row sum is `Σ_B (T' - E₄ + E₅)` up to `O(R⁻¹)`. -/
theorem directExpansion (quad : DeloupTuraevTheorem1) {W : 𝓢(ℝ, ℂ)} (hW : IsSieveWeight W) :
    DirectExpansion W := by
  classical
  intro δ ν hδ _ hν
  obtain ⟨C₁, hC₁, h₁⟩ := exists_coprimeSum_sub_cutExpansion_le (directWeight W)
    (H := 4 / δ) (by positivity)
  obtain ⟨Cτ, hCτ, hτ⟩ := card_idealDivisors_le (s := 1) one_pos
  obtain ⟨K₀, hK₀⟩ := exists_card_idealsLe_le
  set c₀ : ℝ := (absNorm (sixRad : Ideal 𝓔) : ℝ) with hc₀
  have hc₀0 : 0 ≤ c₀ := Nat.cast_nonneg _
  set K₁ := max K₀ 0 with hK₁
  have hK₁0 : 0 ≤ K₁ := le_max_right _ _
  refine ⟨4 * K₁ * C₁ * Cτ * c₀, by positivity, ?_⟩
  intro M N K hwin g b c hP hbc
  obtain ⟨hM, hN, hK, -, hup⟩ := hwin
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  set R : ℝ := 2 * M * N with hR
  have hR1 : 1 ≤ R := by nlinarith
  have hR0 : 0 < R := by linarith
  set S : ℝ := R ^ δ with hS
  have hS1 : 1 ≤ S := Real.one_le_rpow hR1 hδ.le
  set m : Ideal 𝓔 := sixRad * g * (b * c) with hm
  have hg0 : g ≠ ⊥ := hbc.starred.1.1
  have hb0 : b ≠ ⊥ := hbc.pair.left.1.1
  have hc0 : c ≠ ⊥ := hbc.pair.right.1.1
  have hm0 : m ≠ ⊥ := mul_ne_zero (mul_ne_zero sixRad_ne_bot hg0) (mul_ne_zero hb0 hc0)
  -- the squarefree modulus
  have hmsq : Squarefree m := by
    have hcop : IsCoprime (sixRad * g) (b * c) :=
      IsCoprime.mul_left
        (IsCoprime.mul_right (isCoprime_sixRad hbc.pair.left.1).symm
          (isCoprime_sixRad hbc.pair.right.1).symm)
        (IsCoprime.mul_right hbc.left.symm hbc.right.symm)
    exact squarefree_mul_iff.mpr ⟨hcop.isRelPrime,
      squarefree_mul_iff.mpr ⟨(isCoprime_sixRad hbc.starred.1).symm.isRelPrime,
        sixRad_squarefree, hbc.starred.2⟩, hbc.pair.starred.2⟩
  -- the size of the modulus
  have hNg : (1 : ℝ) ≤ absNorm g := one_le_absNorm_real hg0
  have hPN : N / absNorm g ≤ N := div_le_self hN0.le hNg
  have hgP : (absNorm g : ℝ) * (N / absNorm g) = N := mul_div_cancel₀ _ (by linarith)
  have hb2 := norm_le_of_mem_sieveShell hbc.memLeft
  have hc2 := norm_le_of_mem_sieveShell hbc.memRight
  have hNm : (absNorm m : ℝ) ≤ 4 * c₀ * N ^ 2 := by
    have hm' : (absNorm m : ℝ) = c₀ * (absNorm g * (absNorm b * absNorm c)) := by
      rw [hm, map_mul, map_mul, map_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, mul_assoc]
    rw [hm']
    have hP0 : 0 ≤ N / absNorm g := by positivity
    have h1 : (absNorm g : ℝ) * (absNorm b * absNorm c) ≤ absNorm g * ((2 * (N / absNorm g)) *
        (2 * (N / absNorm g))) := by
      gcongr
    have h2 : (absNorm g : ℝ) * ((2 * (N / absNorm g)) * (2 * (N / absNorm g))) ≤ 4 * N ^ 2 := by
      calc (absNorm g : ℝ) * ((2 * (N / absNorm g)) * (2 * (N / absNorm g)))
          = 4 * ((absNorm g : ℝ) * (N / absNorm g)) * (N / absNorm g) := by ring
        _ = 4 * N * (N / absNorm g) := by rw [hgP]
        _ ≤ 4 * N * N := by gcongr
        _ = 4 * N ^ 2 := by ring
    calc c₀ * (absNorm g * (absNorm b * absNorm c))
        ≤ c₀ * (4 * N ^ 2) := mul_le_mul_of_nonneg_left (h1.trans h2) hc₀0
      _ = 4 * c₀ * N ^ 2 := by ring
  have hτm : ((idealDivisors m).card : ℝ) ≤ Cτ * (4 * c₀ * N ^ 2) := by
    have := hτ m hm0
    rw [Real.rpow_one] at this
    exact this.trans (by gcongr)
  -- the power saving
  have hSH : S ^ (-(4 / δ)) = (R ^ 4)⁻¹ := by
    rw [hS, ← Real.rpow_mul hR0.le]
    have : δ * (-(4 / δ)) = -(4 : ℕ) := by push_cast; field_simp
    rw [this, Real.rpow_neg hR0.le, Real.rpow_natCast]
  set E : ℝ := C₁ * ((idealDivisors m).card : ℝ) * S ^ (-(4 / δ)) with hE
  have hE0 : 0 ≤ E := by positivity
  -- the row count
  have hKM : K ≤ M := by
    refine hup.trans ?_
    have : (M * N) ^ (-ν) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (by linarith)
    nlinarith
  have hcard : (((sieveIdeals (span {(72 : 𝓔)}) K).card : ℕ) : ℝ) ≤ K₁ * M := by
    have h1 : (((sieveIdeals (span {(72 : 𝓔)}) K).card : ℕ) : ℝ) ≤ ((idealsLe K).card : ℝ) := by
      exact_mod_cast Finset.card_le_card (sieveIdeals_subset_idealsLe (c := (span {(72 : 𝓔)})))
    calc _ ≤ K₀ * K := h1.trans (hK₀ K hK)
      _ ≤ K₁ * K := by gcongr; exact le_max_left _ _
      _ ≤ K₁ * M := by gcongr
  -- the blocks
  set D : ℕ → BlockData := fun i => block W M N K δ g i with hD
  set Ψ := eisensteinQuadraticCharacter (b * c) with hΨ
  have hsum : ∑ i ∈ range (Nat.size ⌊K⌋₊), ((D i).mainDirect b c - (D i).errFour b c +
      (D i).errFive b c) = ∑ i ∈ range (Nat.size ⌊K⌋₊), ∑ a ∈ (D i).rows,
        if IsCoprime a g then Ψ a * cutExpansion (directWeight W) m (√(M / absNorm a))
          ((D i).A / (5 * (D i).S)) (2 * (D i).A * (D i).S) (D i).L else 0 := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [directBlock_eq _ (sieveWeight_zero hW), Finset.sum_filter]
    rfl
  have hshort : shortRowSum W M K g b c = ∑ i ∈ range (Nat.size ⌊K⌋₊), ∑ a ∈ (D i).rows,
      if IsCoprime a g then Ψ a * coprimeSum (directWeight W) m (√(M / absNorm a)) else 0 := by
    rw [shortRowSum_eq quad hW hM0 hbc.pair, Finset.sum_filter]
    exact (sum_range_rows W M N K δ g hK (fun a => if IsCoprime a g then
      Ψ a * coprimeSum (directWeight W) m (√(M / absNorm a)) else 0)).symm
  have hterm : ∀ i ∈ range (Nat.size ⌊K⌋₊), ∀ a ∈ (D i).rows,
      ‖(if IsCoprime a g then Ψ a * coprimeSum (directWeight W) m (√(M / absNorm a)) else 0) -
        (if IsCoprime a g then Ψ a * cutExpansion (directWeight W) m (√(M / absNorm a))
          ((D i).A / (5 * (D i).S)) (2 * (D i).A * (D i).S) (D i).L else 0)‖ ≤ E := by
    intro i _ a ha
    by_cases hc : IsCoprime a g
    · simp only [hc, ↓reduceIte]
      rw [← mul_sub, norm_mul]
      have hΨ1 : ‖Ψ a‖ ≤ 1 := norm_familyEntry_le a (b * c)
      obtain ⟨-, hn1, hn2, -⟩ := (D i).mem_rows ha
      have hB : (0 : ℝ) < 2 ^ i := by positivity
      have hch := cut_hyps (S := S) hM0 hB hn1 hn2 hS1
      have := h₁ m hmsq (√(M / absNorm a)) S ((D i).A / (5 * (D i).S)) (2 * (D i).A * (D i).S)
        ((D i).L) hch.1 hS1 hch.2.1 hch.2.2.1 hch.2.2.2.1 hch.2.2.2.2
      refine (mul_le_of_le_one_left (norm_nonneg _) hΨ1).trans ?_
      exact this
    · simp only [hc, ↓reduceIte, sub_zero, norm_zero]
      exact hE0
  have hcount : ∑ i ∈ range (Nat.size ⌊K⌋₊), (((D i).rows.card : ℕ) : ℝ) =
      (((sieveIdeals (span {(72 : 𝓔)}) K).card : ℕ) : ℝ) := by
    have := sum_range_rows W M N K δ g hK (fun _ => (1 : ℂ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    exact_mod_cast this
  have hMN : M * N ^ 2 ≤ R ^ 3 := by
    have h1 : 1 ≤ M * N := by nlinarith
    have h2 : N ≤ M * N := by nlinarith
    calc M * N ^ 2 = (M * N) * N := by ring
      _ ≤ (M * N) * (M * N) := by gcongr
      _ ≤ (M * N) * (M * N) * (M * N) := le_mul_of_one_le_right (by positivity) h1
      _ ≤ R ^ 3 := by rw [hR]; nlinarith [pow_pos (mul_pos hM0 hN0) 3]
  set Q : ℝ := 4 * K₁ * C₁ * Cτ * c₀ with hQ
  have hQ0 : 0 ≤ Q := by positivity
  rw [hshort, hsum, ← Finset.sum_sub_distrib]
  simp only [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i hi =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => hterm i hi a ha)).trans ?_)
  calc ∑ i ∈ range (Nat.size ⌊K⌋₊), ∑ a ∈ (D i).rows, E
      = (∑ i ∈ range (Nat.size ⌊K⌋₊), (((D i).rows.card : ℕ) : ℝ)) * E := by
        rw [Finset.sum_mul]
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ = (((sieveIdeals (span {(72 : 𝓔)}) K).card : ℕ) : ℝ) * E := by rw [hcount]
    _ ≤ (K₁ * M) * E := mul_le_mul_of_nonneg_right hcard hE0
    _ ≤ (K₁ * M) * (C₁ * (Cτ * (4 * c₀ * N ^ 2)) * (R ^ 4)⁻¹) := by
        rw [hE, hSH]
        gcongr
    _ = Q * (M * N ^ 2) / R ^ 4 := by rw [hQ]; field_simp
    _ ≤ Q * R ^ 3 / R ^ 4 := by gcongr
    _ = Q / R := by field_simp

end Masullo.QRH.MeanSquare
