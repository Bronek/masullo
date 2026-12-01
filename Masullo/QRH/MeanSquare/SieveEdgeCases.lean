import Masullo.QRH.MeanSquare.SievePairCharacter
import Masullo.QRH.MeanSquare.SieveGcd

/-!
# The edge cases of the local fixed-gcd sum

The edge cases follow [§5, (15)](../../../docs/gl-sieve/report.md#eq-15). When `N / N g < 1` only the diagonal pair `b = c = g`
survives and the local sum is `O(M)` times `localNormSq`. When `K < 1` every good row counts, and
for `N / N g ≥ 1` the row sum of each pair is the complete sum of the reduced pair character,
bounded by [§4, (7)](../../../docs/gl-sieve/report.md#eq-7) after Möbius inversion of the conditions "prime to `6`" and "prime to `g`".
-/

noncomputable section

open NumberField Ideal UniqueFactorizationMonoid
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

private lemma away_of_dvd {a n : Ideal 𝓔} (hn : AwayFromSix n) (h : a ∣ n) : AwayFromSix a :=
  ⟨ne_zero_of_dvd_ne_zero hn.1 h, hn.2.of_isCoprime_of_dvd_left h⟩

private lemma pos_absNorm {a : Ideal 𝓔} (h : a ≠ ⊥) : 0 < absNorm a :=
  Nat.pos_of_ne_zero (by rw [Ne, absNorm_eq_zero_iff]; exact h)

/-- Membership in a shell: the norm window and the starred conditions. -/
private lemma mem_sieveShell_iff {N : ℝ} {b : Ideal 𝓔} (hb : b ∈ sieveShell N) :
    0 < N ∧ Starred b ∧ N < (absNorm b : ℝ) ∧ (absNorm b : ℝ) ≤ 2 * N := by
  classical
  simp only [sieveShell, Finset.mem_filter] at hb
  obtain ⟨hmem, hlt⟩ := hb
  simp only [sieveIdeals, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hmem
  obtain ⟨hle, hsq, hc⟩ := hmem
  have hN : 0 < N := by
    have h1 : 0 < ⌊2 * N⌋₊ := lt_of_lt_of_le (pos_absNorm hsq.ne_zero) hle
    have := Nat.floor_pos.mp h1
    linarith
  refine ⟨hN, ⟨⟨hsq.ne_zero, hc.of_isCoprime_of_dvd_right
    (span_singleton_dvd_span_singleton_iff_dvd.mpr ⟨12, by norm_num⟩)⟩, hsq⟩, hlt, ?_⟩
  exact (Nat.le_floor_iff (by linarith)).mp hle

lemma one_le_sqfreeNorm {a : Ideal 𝓔} : 1 ≤ sqfreeNorm a := by
  have h : goodOddPart a ≠ ⊥ := by
    classical
    unfold goodOddPart
    exact Finset.prod_ne_zero_iff.mpr fun p hp =>
      (prime_of_normalized_factor p (Multiset.mem_toFinset.mp (Finset.mem_filter.mp hp).1)).ne_zero
  unfold sqfreeNorm
  exact Nat.one_le_cast.mpr (pos_absNorm h)


/-- A shell column divisible by `g` with `N g > N` is `g` itself. -/
private lemma eq_of_dvd_of_lt {N : ℝ} {g b : Ideal 𝓔} (hb : b ∈ sieveShell N) (hg : g ∣ b)
    (hN : N / absNorm g < 1) : b = g := by
  obtain ⟨hN0, hbs, hlt, hle⟩ := mem_sieveShell_iff hb
  obtain ⟨b', rfl⟩ := hg
  have hb'0 : b' ≠ ⊥ := fun h => hbs.1.1 (by rw [h, mul_bot])
  have hg0 : g ≠ ⊥ := fun h => hbs.1.1 (by rw [h, bot_mul])
  have hgpos : (0 : ℝ) < absNorm g := Nat.cast_pos.mpr (pos_absNorm hg0)
  have hNg : N < absNorm g := (div_lt_one hgpos).mp hN
  rw [map_mul, Nat.cast_mul] at hle
  have h2 : (absNorm b' : ℝ) < 2 := by
    by_contra h
    push Not at h
    nlinarith
  have h1 : absNorm b' = 1 := by
    have := pos_absNorm hb'0
    have h2' : absNorm b' < 2 := by exact_mod_cast h2
    omega
  rw [Ideal.absNorm_eq_one_iff.mp h1, mul_top]

open Classical in
/-- `P < 1`: only the diagonal pair `b = c = g` occurs. -/
theorem norm_localSum_le_of_lt_one {W : 𝓢(ℝ, ℂ)} (_hW : IsSieveWeight W) :
    ∃ C ≥ (0 : ℝ), ∀ M N K : ℝ, 1 ≤ M → ∀ (g : Ideal 𝓔) (u : QuadraticFamilyClass)
      (z : Ideal 𝓔 → ℂ), N / absNorm g < 1 →
        ‖localSum W M N K g u z‖ ≤ C * M * localNormSq N g u z := by
  obtain ⟨K₀, hK₀⟩ := exists_card_idealsLe_le
  have hK0 : 0 ≤ K₀ := by
    have := hK₀ 1 le_rfl; rw [mul_one] at this; exact (Nat.cast_nonneg _).trans this
  set B := SchwartzMap.seminorm ℝ 0 0 W with hB
  have hB0 : 0 ≤ B := apply_nonneg _ _
  refine ⟨3 * K₀ * B, by positivity, fun M N K hM g u z hP => ?_⟩
  have hdiag : ∀ p ∈ gcdPairs N g u, p = (g, g) := by
    intro p hp
    simp only [gcdPairs, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hb, hc⟩, hsup, -, -⟩ := hp
    exact Prod.ext (eq_of_dvd_of_lt hb (dvd_iff_le.mpr (hsup ▸ le_sup_left)) hP)
      (eq_of_dvd_of_lt hc (dvd_iff_le.mpr (hsup ▸ le_sup_right)) hP)
  have hrows : ∀ a b c : Ideal 𝓔,
      ‖W (absNorm a / M) * (familyEntry a b * familyEntry a c)‖ ≤ B := by
    intro a b c
    rw [norm_mul, norm_mul]
    have h1 := SchwartzMap.norm_le_seminorm ℝ W (absNorm a / M)
    have h2 := norm_familyEntry_le a b
    have h3 := norm_familyEntry_le a c
    calc _ ≤ B * (1 * 1) := by gcongr
      _ = B := by ring
  have hcard : ((gcdRows M K).card : ℝ) ≤ K₀ * (3 * M) :=
    (Nat.cast_le.mpr (Finset.card_le_card (Finset.filter_subset _ _))).trans
      (hK₀ (3 * M) (by linarith))
  have hterm : ∀ p ∈ gcdPairs N g u, ‖z p.1 * conj (z p.2) *
      ∑ a ∈ gcdRows M K, W (absNorm a / M) * (familyEntry a p.1 * familyEntry a p.2)‖ ≤
        localNormSq N g u z * (3 * K₀ * B * M) := by
    intro p hp
    have hpg := hdiag p hp
    have hg : g ∈ (sieveShell N).filter (fun b => g ∣ b ∧ familyClass b = u) := by
      simp only [gcdPairs, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hb, -⟩, -, hu, -⟩ := hp
      rw [hpg] at hb hu
      exact Finset.mem_filter.mpr ⟨hb, dvd_rfl, hu⟩
    have hz : ‖z g‖ ^ 2 ≤ localNormSq N g u z :=
      Finset.single_le_sum (f := fun b => ‖z b‖ ^ 2) (fun _ _ => sq_nonneg _) hg
    rw [norm_mul, norm_mul, Complex.norm_conj, hpg]
    have hs : ‖∑ a ∈ gcdRows M K, W (absNorm a / M) * (familyEntry a g * familyEntry a g)‖ ≤
        3 * K₀ * B * M := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun a _ => hrows a g g).trans ?_)
      rw [Finset.sum_const, nsmul_eq_mul]
      calc _ ≤ K₀ * (3 * M) * B := by gcongr
        _ = _ := by ring
    calc _ ≤ ‖z g‖ * ‖z g‖ * (3 * K₀ * B * M) := by gcongr
      _ = ‖z g‖ ^ 2 * (3 * K₀ * B * M) := by ring
      _ ≤ _ := by gcongr
  have hcp : (gcdPairs N g u).card ≤ 1 := by
    refine (Finset.card_le_card (t := {(g, g)}) fun p hp => ?_).trans (by simp)
    rw [hdiag p hp]; exact Finset.mem_singleton_self _
  have hZ0 : 0 ≤ localNormSq N g u z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  calc ‖localSum W M N K g u z‖ ≤ ∑ p ∈ gcdPairs N g u, ‖z p.1 * conj (z p.2) *
        ∑ a ∈ gcdRows M K, W (absNorm a / M) * (familyEntry a p.1 * familyEntry a p.2)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ _p ∈ gcdPairs N g u, localNormSq N g u z * (3 * K₀ * B * M) :=
        Finset.sum_le_sum hterm
    _ = (gcdPairs N g u).card * (localNormSq N g u z * (3 * K₀ * B * M)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 1 * (localNormSq N g u z * (3 * K₀ * B * M)) := by
        have hc1 : ((gcdPairs N g u).card : ℝ) ≤ 1 := by exact_mod_cast hcp
        have hM0 : 0 ≤ M := by linarith
        exact mul_le_mul_of_nonneg_right hc1 (mul_nonneg hZ0 (by positivity))
    _ = _ := by ring

open Classical in
/-- Substituting `a = d a'`: the sum over the multiples of `d` is the sum at scale `X / N d`,
twisted by `χ d`. -/
private lemma tsum_dvd_ideal (W : 𝓢(ℝ, ℂ)) (χ : Ideal 𝓔 →*₀ ℂ) {d : Ideal 𝓔} (hd : d ≠ ⊥)
    {X : ℝ} :
    ∑' a : Ideal 𝓔, (if d ∣ a then χ a * W (absNorm a / X) else 0) =
      χ d * ∑' a : Ideal 𝓔, χ a * W (absNorm a / (X / absNorm d)) := by
  have hinj : Function.Injective (fun a : Ideal 𝓔 => d * a) := mul_right_injective₀ hd
  have hsupp : Function.support (fun a : Ideal 𝓔 =>
      if d ∣ a then χ a * W (absNorm a / X) else 0) ⊆ Set.range (fun a : Ideal 𝓔 => d * a) := by
    intro a ha
    by_cases h : d ∣ a
    · obtain ⟨a', rfl⟩ := h
      exact ⟨a', rfl⟩
    · exact absurd (by simp [h]) ha
  rw [← hinj.tsum_eq hsupp, ← tsum_mul_left]
  refine tsum_congr fun a => ?_
  simp only [dvd_mul_right, ↓reduceIte, map_mul, Nat.cast_mul]
  have hd0 : (absNorm d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pos_absNorm hd).ne'
  rw [mul_assoc, show (absNorm d : ℝ) * absNorm a / X = absNorm a / (X / absNorm d) by
    field_simp]

open Classical in
private lemma familyEntry_mul_eq {g b c : Ideal 𝓔} (hg : AwayFromSix g) (hb : AwayFromSix b)
    (hc : AwayFromSix c) {a : Ideal 𝓔} (ha : AwayFromSix a) :
    familyEntry a (g * b) * familyEntry a (g * c) =
      quadraticIdealCharacter (hb.mul hc) a * (if IsCoprime a g then 1 else 0) := by
  rw [familyEntry, familyEntry, eisensteinQuadraticCharacter_of_good (hg.mul hb),
    eisensteinQuadraticCharacter_of_good (hg.mul hc),
    quadraticIdealCharacter_mul_common hg hb hc a]
  have hl : IsCoprime a lambdaIdeal := ha.2.of_isCoprime_of_dvd_right
    (lambdaIdeal_dvd_three.trans (span_singleton_dvd_span_singleton_iff_dvd.mpr ⟨2, by norm_num⟩))
  simp [hl]


private lemma absNorm_le_of_weight_ne_zero {W : 𝓢(ℝ, ℂ)} (hW : IsSieveWeight W) {M : ℝ}
    (hM : 0 < M) {a : Ideal 𝓔} (h : W (absNorm a / M) ≠ 0) : (absNorm a : ℝ) ≤ 3 * M := by
  have := (hW.2.2.2 _ h).2
  rw [div_lt_iff₀ hM] at this
  linarith

private lemma summable_of_weight {W : 𝓢(ℝ, ℂ)} (hW : IsSieveWeight W) {M : ℝ} (hM : 0 < M)
    (G : Ideal 𝓔 → ℂ) (hG : ∀ a, G a ≠ 0 → W (absNorm a / M) ≠ 0) : Summable G := by
  classical
  refine summable_of_ne_finset_zero (s := idealsLe (3 * M)) fun a ha => ?_
  by_contra h
  exact ha ((mem_idealsLe (by linarith)).mpr
    (absNorm_le_of_weight_ne_zero hW hM (hG a h)))

open Classical in
/-- The complete row sum of a pair `g b', g c'` is a sum of the reduced pair character, with the
conditions "prime to `6`" and "prime to `g`" removed by Möbius inversion. -/
private lemma exists_norm_rowSum_le {W : 𝓢(ℝ, ℂ)} (hW : IsSieveWeight W) {η : ℝ} (hη : 0 < η) :
    ∃ C ≥ (0 : ℝ), ∀ (M K : ℝ), 0 < M → K < 1 → ∀ g b' c' : Ideal 𝓔,
      Starred (g * b') → Starred (g * c') → IsCoprime b' c' → b' ≠ ⊤ → ∀ Y : ℝ,
      (absNorm b' : ℝ) ≤ Y → (absNorm c' : ℝ) ≤ Y →
      ‖∑ a ∈ gcdRows M K, W (absNorm a / M) * (familyEntry a (g * b') * familyEntry a (g * c'))‖
        ≤ C * (absNorm g : ℝ) ^ η * Y := by
  obtain ⟨A, hA0, hA⟩ := exists_norm_ray_sum_le W
  obtain ⟨D, hD0, hD⟩ := two_pow_card_normalizedFactors_le hη
  set c6 : ℝ := 2 ^ Multiset.card (normalizedFactors (span {(6 : 𝓔)})) with hc6
  refine ⟨D * c6 * A * √3, by positivity,
    fun M K hM hK g b' c' hb hc hbc hb'top Y hbY hcY => ?_⟩
  have hga : AwayFromSix g := away_of_dvd hb.1 (dvd_mul_right _ _)
  have hb'a : AwayFromSix b' := away_of_dvd hb.1 (dvd_mul_left _ _)
  have hc'a : AwayFromSix c' := away_of_dvd hc.1 (dvd_mul_left _ _)
  have hgsq : Squarefree g := hb.2.squarefree_of_dvd (dvd_mul_right _ _)
  have hv : Starred (b' * c') := ⟨hb'a.mul hc'a, squarefree_mul_iff.mpr ⟨hbc.isRelPrime,
    hb.2.squarefree_of_dvd (dvd_mul_left _ _), hc.2.squarefree_of_dvd (dvd_mul_left _ _)⟩⟩
  have hvtop : b' * c' ≠ ⊤ := fun h =>
    hb'top (eq_top_iff.mpr (h ▸ (mul_le_left : b' * c' ≤ b')))
  set f := quadraticConductor (b' * c') with hfdef
  have hf : f ≠ ⊤ := by
    intro h
    apply hvtop
    have : b' * c' ∣ f := dvd_quadraticConductor (b' * c')
    rw [h] at this
    exact eq_top_iff.mpr (le_of_dvd this)
  set Ψ := quadraticIdealCharacter (hb'a.mul hc'a) with hΨ
  have hray : IsRayCharacter f Ψ := quadraticIdealCharacter_isRay _
  have hΨ1 : ∀ a, ‖Ψ a‖ ≤ 1 := norm_quadraticIdealCharacter_le _
  have hsq : ∀ a, IsCoprime a f → Ψ a ^ 2 = 1 := by
    intro a ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [isCoprime_iff_sup_eq, zero_eq_bot, bot_sup_eq] at ha
      exact hf ha
    exact quadraticIdealCharacter_sq _ ha0 ha
  have h6 : span {(6 : 𝓔)} ≠ ⊥ := span_singleton_eq_bot.not.mpr (by norm_num)
  have hr : g * span {(6 : 𝓔)} ≠ ⊥ := mul_ne_zero hga.1 h6
  set r := g * span {(6 : 𝓔)} with hrdef
  set F := (normalizedFactors r).toFinset with hF
  -- the row sum as a sum over all ideals
  have hrow : ∑ a ∈ gcdRows M K, W (absNorm a / M) *
      (familyEntry a (g * b') * familyEntry a (g * c')) =
      ∑' a : Ideal 𝓔, Ψ a * W (absNorm a / M) * (if IsCoprime a r then 1 else 0) := by
    rw [tsum_eq_sum (s := gcdRows M K)]
    · refine Finset.sum_congr rfl fun a ha => ?_
      have haw : AwayFromSix a := (Finset.mem_filter.mp ha).2.1
      rw [familyEntry_mul_eq hga hb'a hc'a haw, if_congr
        (⟨fun h => h.of_mul_right_left, fun h => h.mul_right haw.2⟩ : IsCoprime a r ↔ IsCoprime a g)
        rfl rfl]
      ring
    · intro a ha
      by_cases hcop : IsCoprime a r
      · by_cases hW0 : W (absNorm a / M) = 0
        · rw [hW0, mul_zero, zero_mul]
        · have hai : a ∈ idealsLe (3 * M) :=
            (mem_idealsLe (by linarith)).mpr (absNorm_le_of_weight_ne_zero hW hM hW0)
          by_cases ha0 : a = ⊥
          · rw [ha0, hray.apply_bot, zero_mul, zero_mul]
          · exact absurd (Finset.mem_filter.mpr ⟨hai, ⟨ha0, hcop.of_mul_right_right⟩,
              lt_of_lt_of_le hK one_le_sqfreeNorm⟩) ha
      · simp [hcop]
  have hterm : ∀ a : Ideal 𝓔, Ψ a * W (absNorm a / M) * (if IsCoprime a r then 1 else 0) =
      ∑ t ∈ F.powerset, (if ∏ Q ∈ t, Q ∣ a then Ψ a * W (absNorm a / M) else 0) *
        (idealMoebius (∏ Q ∈ t, Q) : ℂ) := by
    intro a
    rw [← sum_moebius_dvd_ideal hr a, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    split_ifs <;> ring
  have hsum : ∀ t ∈ F.powerset, Summable fun a : Ideal 𝓔 =>
      (if ∏ Q ∈ t, Q ∣ a then Ψ a * W (absNorm a / M) else 0) *
        (idealMoebius (∏ Q ∈ t, Q) : ℂ) := by
    intro t _
    refine summable_of_weight hW hM _ fun a ha h0 => ?_
    apply ha
    simp [h0]
  have hprod : ∀ t ∈ F.powerset, ∏ Q ∈ t, Q ≠ ⊥ := fun t ht =>
    Finset.prod_ne_zero_iff.mpr fun Q hQ =>
      (prime_of_normalized_factor Q
        (Multiset.mem_toFinset.mp (Finset.mem_powerset.mp ht hQ))).ne_zero
  have hsub : ∀ X : ℝ, ∑' a : Ideal 𝓔, Ψ a * W (absNorm a / X) =
      ∑' a : {a : Ideal 𝓔 // a ≠ ⊥}, Ψ a.1 * W (absNorm a.1 / X) := by
    intro X
    refine (tsum_subtype_eq_of_support_subset (s := {a : Ideal 𝓔 | a ≠ ⊥}) ?_).symm
    intro a ha
    simp only [Function.mem_support, ne_eq] at ha
    intro h0
    apply ha
    rw [h0, hray.apply_bot, zero_mul]
  have hF : ∀ t ∈ F.powerset, ‖∑' a : Ideal 𝓔, (if ∏ Q ∈ t, Q ∣ a then
      Ψ a * W (absNorm a / M) else 0) * (idealMoebius (∏ Q ∈ t, Q) : ℂ)‖ ≤
      A * √(absNorm f : ℝ) := by
    intro t ht
    have hd := hprod t ht
    rw [tsum_mul_right, tsum_dvd_ideal W Ψ hd, norm_mul, norm_mul, hsub]
    have hX' : 0 < M / absNorm (∏ Q ∈ t, Q) :=
      div_pos hM (Nat.cast_pos.mpr (pos_absNorm hd))
    have h := hA f Ψ hray (quadraticIdealCharacter_prime_tests hv) hf hsq _ hX'
    calc _ ≤ 1 * (A * √(absNorm f : ℝ)) * 1 := by
          gcongr
          · exact hΨ1 _
          · exact norm_idealMoebius_le _
      _ = _ := by ring
  have hpos : (0 : ℝ) < absNorm g := Nat.cast_pos.mpr (pos_absNorm hga.1)
  have hY0 : 0 ≤ Y := (Nat.cast_nonneg _).trans hbY
  have hNf : (absNorm f : ℝ) ≤ 3 * (Y * Y) := by
    have h := absNorm_quadraticConductor_le (b' * c')
    rw [map_mul] at h
    have h' : (absNorm f : ℝ) ≤ 3 * ((absNorm b' : ℝ) * absNorm c') := by exact_mod_cast h
    nlinarith [(Nat.cast_nonneg (absNorm b') : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (absNorm c') : (0 : ℝ) ≤ _)]
  have hsqf : √(absNorm f : ℝ) ≤ √3 * Y := by
    calc √(absNorm f : ℝ) ≤ √(3 * (Y * Y)) := Real.sqrt_le_sqrt hNf
      _ = √3 * Y := by rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul_self hY0]
  have hcard : ((F.powerset.card : ℕ) : ℝ) ≤ D * (absNorm g : ℝ) ^ η * c6 := by
    rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
    have hcm : Multiset.card (normalizedFactors r) =
        Multiset.card (normalizedFactors g) +
          Multiset.card (normalizedFactors (span {(6 : 𝓔)})) := by
      rw [hrdef, normalizedFactors_mul hga.1 h6, Multiset.card_add]
    calc (2 : ℝ) ^ F.card ≤ 2 ^ Multiset.card (normalizedFactors r) :=
          pow_le_pow_right₀ (by norm_num) (Multiset.toFinset_card_le _)
      _ = 2 ^ Multiset.card (normalizedFactors g) * c6 := by rw [hcm, pow_add]
      _ ≤ _ := by gcongr; exact hD g hga.1 hgsq
  rw [hrow, tsum_congr hterm, Summable.tsum_finsetSum hsum]
  calc _ ≤ ∑ t ∈ F.powerset, A * √(absNorm f : ℝ) := (norm_sum_le _ _).trans
        (Finset.sum_le_sum hF)
    _ = (F.powerset.card : ℝ) * (A * √(absNorm f : ℝ)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (D * (absNorm g : ℝ) ^ η * c6) * (A * (√3 * Y)) := by gcongr
    _ = _ := by ring

open Classical in
/-- `K < 1` with `P ≥ 1`: the complete row sum, by [§4, (7)](../../../docs/gl-sieve/report.md#eq-7) for the reduced pair character. -/
theorem norm_localSum_le_of_K_lt_one {W : 𝓢(ℝ, ℂ)} (hW : IsSieveWeight W) {η : ℝ}
    (hη : 0 < η) :
    ∃ C ≥ (0 : ℝ), ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N → K < 1 →
      ∀ (g : Ideal 𝓔) (u : QuadraticFamilyClass) (z : Ideal 𝓔 → ℂ), 1 ≤ N / absNorm g →
        ‖localSum W M N K g u z‖ ≤
          C * (2 * M * N) ^ η * localNormSq N g u z * (N / absNorm g) ^ 2 := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_norm_rowSum_le hW hη
  obtain ⟨K₀, hK₀⟩ := exists_card_idealsLe_le
  have hK0 : 0 ≤ K₀ := by
    have := hK₀ 1 le_rfl; rw [mul_one] at this; exact (Nat.cast_nonneg _).trans this
  refine ⟨4 * C₁ * K₀, by positivity, fun M N K hM hN hK g u z hP => ?_⟩
  have hM0 : 0 < M := by linarith
  have hg0 : g ≠ ⊥ := by
    rintro rfl
    simp at hP
    linarith
  have hgpos : (0 : ℝ) < absNorm g := Nat.cast_pos.mpr (pos_absNorm hg0)
  set P := N / (absNorm g : ℝ) with hPdef
  have hgN : (absNorm g : ℝ) ≤ N := by
    rw [hPdef, le_div_iff₀ hgpos] at hP; linarith
  have hE : (absNorm g : ℝ) ^ η ≤ (2 * M * N) ^ η :=
    Real.rpow_le_rpow hgpos.le (by nlinarith) hη.le
  have hE0 : 0 ≤ (2 * M * N) ^ η := by positivity
  set B := C₁ * (2 * M * N) ^ η * (2 * P) with hB
  set S := (sieveShell N).filter (fun b => g ∣ b ∧ familyClass b = u) with hS
  have hpair : ∀ p ∈ gcdPairs N g u,
      ‖∑ a ∈ gcdRows M K, W (absNorm a / M) * (familyEntry a p.1 * familyEntry a p.2)‖ ≤ B := by
    rintro ⟨b, c⟩ hp
    simp only [gcdPairs, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨hb, hc⟩, hsup, -, -⟩ := hp
    obtain ⟨-, hbs, hblt, hble⟩ := mem_sieveShell_iff hb
    obtain ⟨-, hcs, hclt, hcle⟩ := mem_sieveShell_iff hc
    obtain ⟨b', hb'⟩ : g ∣ b := dvd_iff_le.mpr (hsup ▸ le_sup_left)
    obtain ⟨c', hc'⟩ : g ∣ c := dvd_iff_le.mpr (hsup ▸ le_sup_right)
    subst hb' hc'
    have hbc : IsCoprime b' c' := by
      refine isCoprime_iff_sup_eq.mpr (mul_left_cancel₀ hg0 ?_)
      rw [Ideal.mul_sup, mul_top]
      exact hsup
    have hb'top : b' ≠ ⊤ := by
      rintro rfl
      rw [mul_top] at hblt
      linarith
    have hNb : (absNorm b' : ℝ) ≤ 2 * P := by
      rw [map_mul, Nat.cast_mul] at hble
      rw [hPdef, mul_div_assoc', le_div_iff₀ hgpos]
      linarith
    have hNc : (absNorm c' : ℝ) ≤ 2 * P := by
      rw [map_mul, Nat.cast_mul] at hcle
      rw [hPdef, mul_div_assoc', le_div_iff₀ hgpos]
      linarith
    dsimp only
    refine (hC₁ M K hM0 hK g b' c' hbs hcs hbc hb'top (2 * P) hNb hNc).trans ?_
    rw [hB]
    gcongr
  have hSle : (S.card : ℝ) ≤ K₀ * (2 * P) := by
    have hsub : S ⊆ (idealsLe (2 * P)).image (fun b' => g * b') := by
      intro b hb
      obtain ⟨hb, hdvd, -⟩ := Finset.mem_filter.mp hb
      obtain ⟨-, -, -, hble⟩ := mem_sieveShell_iff hb
      obtain ⟨b', rfl⟩ := hdvd
      refine Finset.mem_image.mpr ⟨b', (mem_idealsLe (by linarith)).mpr ?_, rfl⟩
      rw [map_mul, Nat.cast_mul] at hble
      rw [hPdef, mul_div_assoc', le_div_iff₀ hgpos]
      linarith
    have h2P : 1 ≤ 2 * P := by linarith
    calc (S.card : ℝ) ≤ ((idealsLe (2 * P)).image (fun b' => g * b')).card :=
          Nat.cast_le.mpr (Finset.card_le_card hsub)
      _ ≤ (idealsLe (2 * P)).card := Nat.cast_le.mpr Finset.card_image_le
      _ ≤ K₀ * (2 * P) := hK₀ _ h2P
  have hZ0 : 0 ≤ localNormSq N g u z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hpairs : ∑ p ∈ gcdPairs N g u, ‖z p.1‖ * ‖z p.2‖ ≤ (S.card : ℝ) * localNormSq N g u z := by
    have hsub : gcdPairs N g u ⊆ S ×ˢ S := by
      intro p hp
      simp only [gcdPairs, Finset.mem_filter, Finset.mem_product] at hp
      obtain ⟨⟨hb, hc⟩, hsup, hu1, hu2⟩ := hp
      simp only [hS, Finset.mem_product, Finset.mem_filter]
      exact ⟨⟨hb, dvd_iff_le.mpr (hsup ▸ le_sup_left), hu1⟩,
        hc, dvd_iff_le.mpr (hsup ▸ le_sup_right), hu2⟩
    calc _ ≤ ∑ p ∈ S ×ˢ S, ‖z p.1‖ * ‖z p.2‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (∑ b ∈ S, ‖z b‖) ^ 2 := by rw [Finset.sum_product, sq, Finset.sum_mul_sum]
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  have hB0 : 0 ≤ B := by
    rw [hB]; have : 0 ≤ P := by linarith
    positivity
  calc ‖localSum W M N K g u z‖
      ≤ ∑ p ∈ gcdPairs N g u, ‖z p.1 * conj (z p.2) *
        ∑ a ∈ gcdRows M K, W (absNorm a / M) * (familyEntry a p.1 * familyEntry a p.2)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ gcdPairs N g u, (‖z p.1‖ * ‖z p.2‖) * B :=
        Finset.sum_le_sum fun p hp => by
          rw [norm_mul, norm_mul, Complex.norm_conj]
          exact mul_le_mul_of_nonneg_left (hpair p hp) (by positivity)
    _ = (∑ p ∈ gcdPairs N g u, ‖z p.1‖ * ‖z p.2‖) * B := by rw [Finset.sum_mul]
    _ ≤ ((S.card : ℝ) * localNormSq N g u z) * B := mul_le_mul_of_nonneg_right hpairs hB0
    _ ≤ ((K₀ * (2 * P)) * localNormSq N g u z) * B := by gcongr
    _ = 4 * C₁ * K₀ * (2 * M * N) ^ η * localNormSq N g u z * P ^ 2 := by rw [hB]; ring

end Masullo.QRH.MeanSquare
