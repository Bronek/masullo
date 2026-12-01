import Masullo.QRH.MeanSquare.SieveErrors

/-!
# The local sum as a reduced pair form

In [§4, (9)](../../../docs/gl-sieve/report.md#eq-9), dividing out the gcd `g` of a column pair turns the
local sum `localSum` (original column indices, rows `a` with `s(a) > K`) into the bilinear form
`pairForm` on coprime reduced indices. Its kernel is the complete row sum over `(a, s g) = 1`
with character `χ_{bc}`, minus the short row sum over `s(a) ≤ K`.
-/

noncomputable section

open NumberField Ideal Finset
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

private instance : IsCyclotomicExtension {3} ℚ (CyclotomicField 3 ℚ) :=
  CyclotomicField.isCyclotomicExtension 3 ℚ

open Classical in
/-- `Σ_{N a ≤ 3M, (a, s g) = 1} W(N a / M) Ψ(a)` with `Ψ = χ_{bc}`. -/
def completeRowSum (W : 𝓢(ℝ, ℂ)) (M : ℝ) (g b c : Ideal 𝓔) : ℂ :=
  ∑ a ∈ (idealsLe (3 * M)).filter (fun a => IsCoprime a (sixRad * g)),
    W (absNorm a / M) * eisensteinQuadraticCharacter (b * c) a

open Classical in
/-- The same sum restricted to `s(a) ≤ K`. -/
def shortRowSum (W : 𝓢(ℝ, ℂ)) (M K : ℝ) (g b c : Ideal 𝓔) : ℂ :=
  ∑ a ∈ (idealsLe (3 * M)).filter (fun a => IsCoprime a (sixRad * g) ∧ sqfreeNorm a ≤ K),
    W (absNorm a / M) * eisensteinQuadraticCharacter (b * c) a

private lemma dvd_lambda_sq : (span {(3 : 𝓔)}) ∣ lambdaIdeal * lambdaIdeal := by
  have h : eisOmega ^ 2 + eisOmega + 1 = 0 :=
    IsCyclotomicExtension.Rat.Three.eta_sq_add_eta_add_one
      (IsCyclotomicExtension.zeta_spec 3 ℚ (CyclotomicField 3 ℚ))
  unfold lambdaIdeal
  rw [Ideal.span_singleton_mul_span_singleton, span_singleton_dvd_span_singleton_iff_dvd]
  exact ⟨-eisOmega, by linear_combination h⟩

private lemma awayFromSix_iff_coprime_sixRad {a : Ideal 𝓔} :
    AwayFromSix a ↔ a ≠ ⊥ ∧ IsCoprime a sixRad := by
  refine ⟨fun h => ⟨h.1, isCoprime_sixRad h⟩, fun ⟨h0, h⟩ => ⟨h0, ?_⟩⟩
  have hl : IsCoprime a lambdaIdeal :=
    h.of_isCoprime_of_dvd_right (dvd_mul_left _ _)
  have h2 : IsCoprime a (span {(2 : 𝓔)}) :=
    h.of_isCoprime_of_dvd_right (dvd_mul_right _ _)
  have h3 : IsCoprime a (span {(3 : 𝓔)}) :=
    (hl.mul_right hl).of_isCoprime_of_dvd_right dvd_lambda_sq
  have : span {(6 : 𝓔)} = span {(2 : 𝓔)} * span {(3 : 𝓔)} := by
    rw [Ideal.span_singleton_mul_span_singleton]; norm_num
  rw [this]
  exact h2.mul_right h3

private lemma coprime_sixRad_mul_iff {a g : Ideal 𝓔} :
    IsCoprime a (sixRad * g) ↔ AwayFromSix a ∧ IsCoprime a g := by
  have hne : sixRad ≠ (⊤ : Ideal 𝓔) := by
    intro h
    exact lambdaIdeal_prime.not_isUnit (isUnit_of_dvd_unit (dvd_mul_left _ _)
      (h ▸ (Ideal.isUnit_iff.mpr rfl) : IsUnit sixRad))
  constructor
  · intro h
    have hs : IsCoprime a sixRad := h.of_isCoprime_of_dvd_right (dvd_mul_right _ _)
    have h0 : a ≠ ⊥ := by
      rintro rfl
      rw [isCoprime_iff_sup_eq, bot_sup_eq] at hs
      exact hne hs
    exact ⟨awayFromSix_iff_coprime_sixRad.mpr ⟨h0, hs⟩,
      h.of_isCoprime_of_dvd_right (dvd_mul_left _ _)⟩
  · rintro ⟨ha, hg⟩
    exact (isCoprime_sixRad ha).mul_right hg

private lemma chi_mul_self {g a : Ideal 𝓔} (hg : AwayFromSix g) (ha : AwayFromSix a)
    (h : IsCoprime a g) :
    eisensteinQuadraticCharacter g a * eisensteinQuadraticCharacter g a = 1 := by
  rw [eisensteinQuadraticCharacter_of_good hg, ← sq]
  have hl : IsCoprime a lambdaIdeal :=
    ha.coprime_three.of_isCoprime_of_dvd_right lambdaIdeal_dvd_three
  exact quadraticIdealCharacter_sq hg ha.1
    ((h.mul_right hl).of_isCoprime_of_dvd_right (quadraticConductor_dvd g))

/-- The rows of `localSum` against the complete minus the short row sum. -/
theorem completeRowSum_sub_shortRowSum (W : 𝓢(ℝ, ℂ)) (M K : ℝ) {g b c : Ideal 𝓔}
    (hg : AwayFromSix g) (hb : AwayFromSix b) (hc : AwayFromSix c) :
    completeRowSum W M g b c - shortRowSum W M K g b c =
      ∑ a ∈ gcdRows M K, W (absNorm a / M) * (familyEntry a (g * b) * familyEntry a (g * c)) := by
  classical
  have hsplit : completeRowSum W M g b c = shortRowSum W M K g b c +
      ∑ a ∈ (idealsLe (3 * M)).filter (fun a => IsCoprime a (sixRad * g) ∧ ¬ sqfreeNorm a ≤ K),
        W (absNorm a / M) * eisensteinQuadraticCharacter (b * c) a := by
    unfold completeRowSum shortRowSum
    rw [← Finset.sum_filter_add_sum_filter_not
      ((idealsLe (3 * M)).filter (fun a => IsCoprime a (sixRad * g)))
      (fun a => sqfreeNorm a ≤ K), Finset.filter_filter, Finset.filter_filter]
  rw [hsplit, add_sub_cancel_left]
  have hvan : ∀ a ∈ gcdRows M K, W (absNorm a / M) *
      (familyEntry a (g * b) * familyEntry a (g * c)) ≠ 0 → IsCoprime a g := by
    intro a ha hne
    by_contra hn
    apply hne
    have haw : AwayFromSix a := (Finset.mem_filter.mp ha).2.1
    have : eisensteinQuadraticCharacter g a = 0 :=
      (eisensteinQuadraticCharacter_eq_zero_iff hg haw).mpr hn
    simp only [familyEntry, eisensteinQuadraticCharacter_mul hg hb haw, this, zero_mul,
      mul_zero]
  rw [← Finset.sum_filter_of_ne hvan]
  refine Finset.sum_congr ?_ ?_
  · ext a
    simp only [gcdRows, Finset.mem_filter, coprime_sixRad_mul_iff, not_le]
    tauto
  · intro a ha
    have haw : AwayFromSix a := (Finset.mem_filter.mp (Finset.mem_filter.mp ha).1).2.1
    have hcop : IsCoprime a g := (Finset.mem_filter.mp ha).2
    simp only [familyEntry, eisensteinQuadraticCharacter_mul hg hb haw,
      eisensteinQuadraticCharacter_mul hg hc haw, eisensteinQuadraticCharacter_mul hb hc haw]
    have h1 := chi_mul_self hg haw hcop
    congr 1
    linear_combination (eisensteinQuadraticCharacter b a * eisensteinQuadraticCharacter c a) *
      (-h1)

private lemma reducedCoeff_eq {N : ℝ} {g : Ideal 𝓔} {u : QuadraticFamilyClass}
    {z : Ideal 𝓔 → ℂ} {b : Ideal 𝓔} (hb : reducedCoeff N g u z b ≠ 0) :
    reducedCoeff N g u z b = z (g * b) := by
  simp only [reducedCoeff, reducedCoeff_ne_zero hb, and_self, ↓reduceIte]

private lemma mem_gcdPairs_of_reducedCoeff {N : ℝ} {g : Ideal 𝓔} {u : QuadraticFamilyClass}
    {z : Ideal 𝓔 → ℂ} {b c : Ideal 𝓔} (hb : reducedCoeff N g u z b ≠ 0)
    (hc : reducedCoeff N g u z c ≠ 0) (hbc : IsCoprime b c) :
    (g * b, g * c) ∈ gcdPairs N g u := by
  classical
  obtain ⟨hbg, hbs, hbu⟩ := reducedCoeff_ne_zero hb
  obtain ⟨hcg, hcs, hcu⟩ := reducedCoeff_ne_zero hc
  obtain ⟨-, hSg, -, -⟩ := isReducedPair_of_reducedCoeff hb hc hbc
  simp only [gcdPairs, Finset.mem_filter, Finset.mem_product]
  refine ⟨⟨hbs, hcs⟩, ?_, hbu, hcu⟩
  rw [← Ideal.mul_sup, isCoprime_iff_sup_eq.mp hbc, Ideal.mul_top]

theorem localSum_eq_pairForm (W : 𝓢(ℝ, ℂ)) (M N K : ℝ) (g : Ideal 𝓔)
    (u : QuadraticFamilyClass) (z : Ideal 𝓔 → ℂ) :
    localSum W M N K g u z =
      pairForm N g u z (fun b c => completeRowSum W M g b c - shortRowSum W M K g b c) := by
  classical
  unfold localSum pairForm
  symm
  refine Finset.sum_bij_ne_zero (fun p _ _ => (g * p.1, g * p.2)) ?_ ?_ ?_ ?_
  · intro p hp hne
    have h1 : reducedCoeff N g u z p.1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have h2 : reducedCoeff N g u z p.2 ≠ 0 := by
      intro h
      apply hne
      simp [h]
    exact mem_gcdPairs_of_reducedCoeff h1 h2 (Finset.mem_filter.mp hp).2
  · intro p hp hne q hq hne' h
    have h1 : reducedCoeff N g u z p.1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    obtain ⟨-, hSg, -, -⟩ := isReducedPair_of_reducedCoeff
      (c := p.2) h1 (by intro h; apply hne; simp [h]) (Finset.mem_filter.mp hp).2
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (mul_left_cancel₀ hSg.1.1 h.1) (mul_left_cancel₀ hSg.1.1 h.2)
  · rintro ⟨B, C⟩ hBC hne
    simp only [gcdPairs, Finset.mem_filter, Finset.mem_product] at hBC
    obtain ⟨⟨hB, hC⟩, hsup, huB, huC⟩ := hBC
    have hzB : z B ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have hzC : z C ≠ 0 := by
      intro h
      apply hne
      simp [h]
    have hgB : g ∣ B := dvd_iff_le.mpr (hsup ▸ le_sup_left)
    have hgC : g ∣ C := dvd_iff_le.mpr (hsup ▸ le_sup_right)
    obtain ⟨b, rfl⟩ := hgB
    obtain ⟨c, rfl⟩ := hgC
    have hSB := (starred_of_mem_sieveShell hB).2.1
    have hSC := (starred_of_mem_sieveShell hC).2.1
    have hg0 : g ≠ ⊥ := (starred_of_dvd hSB (dvd_mul_right g b)).1.1
    have hcop : IsCoprime b c := by
      rw [isCoprime_iff_sup_eq]
      have : g * (b ⊔ c) = g * ⊤ := by rw [Ideal.mul_sup, Ideal.mul_top]; exact hsup
      exact mul_left_cancel₀ hg0 this
    have hbg : IsCoprime b g := by
      have := IsRelPrime.of_squarefree_mul hSB.2 (dvd_iff_le.mpr le_sup_left)
        (dvd_iff_le.mpr le_sup_right)
      exact (isCoprime_iff_sup_eq.mpr (Ideal.isUnit_iff.mp this)).symm
    have hcg : IsCoprime c g := by
      have := IsRelPrime.of_squarefree_mul hSC.2 (dvd_iff_le.mpr le_sup_left)
        (dvd_iff_le.mpr le_sup_right)
      exact (isCoprime_iff_sup_eq.mpr (Ideal.isUnit_iff.mp this)).symm
    have hb : reducedCoeff N g u z b ≠ 0 := by
      simp only [reducedCoeff, hbg, hB, huB, and_self, ↓reduceIte]
      exact hzB
    have hc : reducedCoeff N g u z c ≠ 0 := by
      simp only [reducedCoeff, hcg, hC, huC, and_self, ↓reduceIte]
      exact hzC
    refine ⟨(b, c), ?_, ?_, rfl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨mem_sieveShell_of_reducedCoeff hb, mem_sieveShell_of_reducedCoeff hc⟩, hcop⟩
    · obtain ⟨hrp, hSg, -, -⟩ := isReducedPair_of_reducedCoeff hb hc hcop
      simp only []
      rw [completeRowSum_sub_shortRowSum W M K hSg.1 hrp.left.1 hrp.right.1]
      rw [reducedCoeff_eq hb, reducedCoeff_eq hc]
      intro h
      apply hne
      simpa using h
  · intro p hp hne
    have h1 : reducedCoeff N g u z p.1 ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hne)
    have h2 : reducedCoeff N g u z p.2 ≠ 0 := by
      intro h
      apply hne
      simp [h]
    obtain ⟨hrp, hSg, -, -⟩ := isReducedPair_of_reducedCoeff h1 h2 (Finset.mem_filter.mp hp).2
    simp only []
    rw [completeRowSum_sub_shortRowSum W M K hSg.1 hrp.left.1 hrp.right.1,
      reducedCoeff_eq h1, reducedCoeff_eq h2]

end Masullo.QRH.MeanSquare
