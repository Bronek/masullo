import Masullo.QRH.MeanSquare.SieveExpansion
import Masullo.QRH.MeanSquare.SieveCoprimeSum
import Masullo.QRH.MeanSquare.SieveSquareDecomp

/-!
# The dual expansion of the complete row sum

In [§4, (9)](../../../docs/gl-sieve/report.md#eq-9), Möbius over `e ∣ s g` and the exact Poisson formula [(E3)](../../../docs/gl-sieve/examples.md#eq-e3)
for `Ψ = χ_{bc}` turn the complete row sum into a sum over `j = a₁ a₂ v²`. Cutting at
`N a₂ ≤ K` and applying [§4, (11)](../../../docs/gl-sieve/report.md#eq-11) with [(E2)](../../../docs/gl-sieve/examples.md#eq-e2) at scale `V = √(N(bc) / (X N(a₁ a₂)))` gives the dual terms
of the blocks, up to `O(R⁻¹)` (`dualExpansion`).
-/

noncomputable section

open NumberField Ideal Finset
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

lemma absNorm_sixRad : absNorm sixRad = 12 := by
  have h2 : absNorm (span {(2 : 𝓔)}) = 4 := by
    rw [Ideal.absNorm_span_singleton]
    have h3 : Module.finrank ℤ 𝓔 = 2 := by
      rw [RingOfIntegers.rank, IsCyclotomicExtension.Rat.finrank 3,
        Nat.totient_prime Nat.prime_three]
    have : (2 : 𝓔) = algebraMap ℤ 𝓔 2 := by simp
    rw [this, Algebra.norm_algebraMap, h3]
    norm_num
  rw [sixRad, map_mul, h2, absNorm_lambdaIdeal]


section pair

variable {N : ℝ} {g b c : Ideal 𝓔}

lemma SupportedPair.norm_prod_bounds (h : SupportedPair N g b c) (hP : 1 ≤ N / absNorm g) :
    (N / absNorm g) ^ 2 < (absNorm (b * c) : ℝ) ∧
      (absNorm (b * c) : ℝ) ≤ 4 * (N / absNorm g) ^ 2 := by
  have hP0 : 0 ≤ N / absNorm g := by linarith
  obtain ⟨hb1, hb2, -⟩ := (mem_sieveShell hP0).mp h.memLeft
  obtain ⟨hc1, hc2, -⟩ := (mem_sieveShell hP0).mp h.memRight
  rw [map_mul, Nat.cast_mul]
  constructor
  · calc (N / absNorm g) ^ 2 = N / absNorm g * (N / absNorm g) := sq _
      _ < _ := mul_lt_mul'' hb1 hc1 hP0 hP0
  · calc (absNorm b : ℝ) * absNorm c ≤ 2 * (N / absNorm g) * (2 * (N / absNorm g)) :=
        mul_le_mul hb2 hc2 (Nat.cast_nonneg _) (by positivity)
      _ = _ := by ring

lemma SupportedPair.ne_top (h : SupportedPair N g b c) (hP : 1 ≤ N / absNorm g) :
    b * c ≠ ⊤ := by
  intro htop
  have h1 := (h.norm_prod_bounds hP).1
  rw [htop, Ideal.absNorm_top, Nat.cast_one] at h1
  nlinarith

lemma SupportedPair.one_le_norm_prod (h : SupportedPair N g b c) (hP : 1 ≤ N / absNorm g) :
    1 ≤ (absNorm (b * c) : ℝ) := by
  have := (h.norm_prod_bounds hP).1
  nlinarith

/-- The hypotheses of the exact Poisson formula [(E3)](../../../docs/gl-sieve/examples.md#eq-e3) for the pair character. -/
lemma pair_poisson_hyps (quad : DeloupTuraevTheorem1) {b c : Ideal 𝓔} (h : IsReducedPair b c)
    (hbc : b * c ≠ ⊤) :
    IsRayCharacter (b * c) (eisensteinQuadraticCharacter (b * c)) ∧
    RayPrimeTests (b * c) (eisensteinQuadraticCharacter (b * c)) ∧
    ∀ a, IsCoprime a (b * c) → eisensteinQuadraticCharacter (b * c) a ^ 2 = 1 := by
  have hc := quadraticConductor_pair quad h
  refine ⟨?_, ?_, ?_⟩
  · have := quadraticIdealCharacter_isRay h.starred.1
    rw [hc] at this
    rwa [eisensteinQuadraticCharacter_of_good h.starred.1]
  · have := quadraticIdealCharacter_prime_tests h.starred
    rw [hc] at this
    rw [eisensteinQuadraticCharacter_of_good h.starred.1]
    exact this
  · intro a ha
    have ha0 : a ≠ ⊥ := by
      rintro rfl
      rw [isCoprime_iff_sup_eq, bot_sup_eq] at ha
      exact hbc ha
    exact pairCharacter_sq quad h ha0 ha

end pair


section mobius

/-- The nonzero ideals. -/
local notation "NZ" => {v : Ideal 𝓔 // v ≠ ⊥}

open Classical in
/-- The multiples of `e` among the terms of `Σ_a Ψ(a) W(N a / X)`. -/
lemma tsum_ite_dvd_char (Ψ : Ideal 𝓔 →*₀ ℂ) (W : 𝓢(ℝ, ℂ)) {e : Ideal 𝓔} (he : e ≠ ⊥) (X : ℝ) :
    ∑' v : NZ, (if e ∣ v.1 then Ψ v.1 * W (absNorm v.1 / X) else 0) =
      Ψ e * ∑' w : NZ, Ψ w.1 * W (absNorm w.1 / (X / absNorm e)) := by
  have hNe : (0 : ℝ) < absNorm e := lt_of_lt_of_le one_pos (one_le_absNorm he)
  let g : NZ → NZ := fun w => ⟨e * w.1, mul_ne_zero he w.2⟩
  have hg : Function.Injective g := fun x y h => by
    apply Subtype.ext
    exact mul_left_cancel₀ he (congrArg Subtype.val h)
  rw [← hg.tsum_eq (f := fun v : NZ => if e ∣ v.1 then Ψ v.1 * W (absNorm v.1 / X) else 0),
    ← tsum_mul_left]
  · refine tsum_congr fun w => ?_
    have : e ∣ (g w).1 := dvd_mul_right _ _
    simp only [this, ↓reduceIte, g, map_mul, Nat.cast_mul]
    have h2 : (absNorm e * absNorm w.1 : ℝ) / X = absNorm w.1 / (X / absNorm e) := by
      field_simp
    rw [h2]
    ring
  · intro v hv
    have hdv : e ∣ v.1 := by
      by_contra h
      exact hv (by simp [h])
    obtain ⟨w, hw⟩ := hdv
    have hw0 : w ≠ ⊥ := by
      rintro rfl
      exact v.2 (by rw [hw, mul_bot])
    exact ⟨⟨w, hw0⟩, Subtype.ext hw.symm⟩

open Classical in
/-- Möbius over `e ∣ s g`: the complete row sum as a sum over `e` of rescaled full sums. -/
theorem completeRowSum_eq {W : 𝓢(ℝ, ℂ)} (hW : IsSieveWeight W) {M : ℝ} (hM : 0 < M)
    {g : Ideal 𝓔} (hg : Starred g) (b c : Ideal 𝓔) :
    completeRowSum W M g b c = ∑ e ∈ idealDivisors (sixRad * g), mu e *
      (eisensteinQuadraticCharacter (b * c) e * ∑' a : NZ,
        eisensteinQuadraticCharacter (b * c) a.1 * W (absNorm a.1 / (M / absNorm e))) := by
  set Ψ := eisensteinQuadraticCharacter (b * c) with hΨ
  have hsg : Squarefree (sixRad * g) := squarefree_mul_iff.mpr
    ⟨(isCoprime_sixRad hg.1).symm.isRelPrime, sixRad_squarefree, hg.2⟩
  have hsg0 : sixRad * g ≠ ⊥ := hsg.ne_zero
  have hΨ1 : ∀ a, ‖Ψ a‖ ≤ 1 := fun a => norm_familyEntry_le a (b * c)
  set F : Ideal 𝓔 → ℂ := fun a => if IsCoprime a (sixRad * g) then
    Ψ a * W (absNorm a / M) else 0 with hF
  have hsgtop : sixRad * g ≠ ⊤ := by
    intro h
    have := congrArg absNorm h
    rw [map_mul, absNorm_sixRad, Ideal.absNorm_top] at this
    have h1 : 1 ≤ absNorm g := Nat.pos_of_ne_zero (by rw [Ne, absNorm_eq_zero_iff]; exact hg.1.1)
    omega
  have hF0 : F ⊥ = 0 := by
    simp only [hF]
    rw [ite_eq_right_iff]
    intro h
    rw [isCoprime_iff_sup_eq, bot_sup_eq] at h
    exact absurd h hsgtop
  have hfin : ∀ a ∈ idealsLe (3 * M), F a ≠ 0 → a ≠ ⊥ := fun a _ h ha => h (ha ▸ hF0)
  -- step 1: the finite sum is a sum over nonzero ideals
  have h1 : completeRowSum W M g b c = ∑' v : NZ, F v.1 := by
    have e1 : completeRowSum W M g b c = ∑ a ∈ idealsLe (3 * M), F a := by
      unfold completeRowSum
      rw [hF, Finset.sum_filter]
      refine Finset.sum_congr rfl fun a _ => ?_
      by_cases h : IsCoprime a (sixRad * g)
      · simp only [h, ↓reduceIte]; ring
      · simp only [h, ↓reduceIte]
    rw [e1, ← Finset.sum_filter_of_ne hfin, ← Finset.sum_subtype_eq_sum_filter,
      tsum_eq_sum (s := (idealsLe (3 * M)).subtype (· ≠ ⊥))]
    intro v hv
    simp only [hF]
    rw [ite_eq_right_iff]
    intro hcop
    have hn : ¬ (absNorm v.1 : ℝ) ≤ 3 * M := fun h =>
      hv (Finset.mem_subtype.mpr ((mem_idealsLe (by linarith)).mpr h))
    have : W (absNorm v.1 / M) = 0 := by
      by_contra hne
      have := (hW.2.2.2 _ hne).2
      rw [div_lt_iff₀ hM] at this
      linarith
    rw [this, mul_zero]
  -- step 2: Möbius
  have hpt : ∀ v : NZ, F v.1 = ∑ e ∈ idealDivisors (sixRad * g),
      mu e * if e ∣ v.1 then Ψ v.1 * W (absNorm v.1 / M) else 0 := by
    intro v
    have := sum_mu_dvd_dvd hsg (T := idealDivisors (sixRad * g))
      (fun r hr => (mem_idealDivisors hsg0).mpr hr) (b := v.1)
    calc F v.1 = (if IsCoprime v.1 (sixRad * g) then (1 : ℂ) else 0) *
          (Ψ v.1 * W (absNorm v.1 / M)) := by
          simp only [hF]; split_ifs <;> simp
      _ = _ := by
          rw [← this, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrm := (mem_idealDivisors hsg0).mp hr
          by_cases h : r ∣ v.1 <;> simp [h, hrm]
  have hsum : ∀ e : Ideal 𝓔, Summable fun v : NZ =>
      mu e * if e ∣ v.1 then Ψ v.1 * W (absNorm v.1 / M) else 0 := fun e => by
    refine Summable.of_norm_bounded ((summable_norm_comp_absNorm W hM).mul_left ‖mu e‖)
      fun v => ?_
    rw [norm_mul]
    gcongr
    split_ifs
    · rw [norm_mul]
      exact mul_le_of_le_one_left (norm_nonneg _) (hΨ1 _)
    · simp
  rw [h1]
  simp_rw [hpt]
  rw [Summable.tsum_finsetSum fun e _ => hsum e]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [tsum_mul_left, tsum_ite_dvd_char Ψ W (ne_bot_of_mem_idealDivisors hsg0 he) M]

end mobius


section triples

/-- The nonzero ideals. -/
local notation "NZ" => {v : Ideal 𝓔 // v ≠ ⊥}

open Classical in
/-- A sum over square triples with `a₂ ∈ A` is the iterated sum over `a₁ ∣ s`, `a₂ ∈ A`,
`v ≠ ⊥`. -/
lemma tsum_squareTriple_head (A : Finset (Ideal 𝓔)) (hA : ∀ a ∈ A, Starred a)
    (H : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔 → ℂ)
    (hH : Summable fun t : {t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔 // SquareTriple t} => H t.1) :
    ∑' t : {t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔 // SquareTriple t},
        (if t.1.2.1 ∈ A then H t.1 else 0) =
      ∑ a₁ ∈ idealDivisors sixRad, ∑ a₂ ∈ A, ∑' v : NZ, H (a₁, a₂, v.1) := by
  set Φ : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔 → ℂ :=
    fun t => if SquareTriple t ∧ t.2.1 ∈ A then H t else 0 with hΦ
  have hsupp : Function.support Φ ⊆ {t | SquareTriple t} := by
    intro t ht
    by_contra h
    exact ht (by simp only [hΦ]; rw [ite_eq_right_iff]; intro h'; exact absurd h'.1 h)
  have h1 : ∑' t : {t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔 // SquareTriple t},
        (if t.1.2.1 ∈ A then H t.1 else 0) = ∑' t, Φ t := by
    rw [← tsum_subtype_eq_of_support_subset hsupp]
    refine tsum_congr fun t => ?_
    simp only [hΦ, t.2, true_and]
  have hsum : Summable Φ := by
    have h2 : Summable fun t : {t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔 // SquareTriple t} => Φ t.1 := by
      refine Summable.of_norm_bounded hH.norm fun t => ?_
      simp only [hΦ, t.2, true_and]
      split_ifs <;> simp
    have hz : ∀ t ∉ Set.range (Subtype.val : {t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔 //
        SquareTriple t} → _), Φ t = 0 := by
      intro t ht
      by_contra h
      exact ht ⟨⟨t, hsupp (Function.mem_support.mpr h)⟩, rfl⟩
    exact (Subtype.val_injective.summable_iff hz).mp h2
  rw [h1, hsum.tsum_prod' fun a => hsum.prod_factor a]
  have hzero1 : ∀ a₁ ∉ idealDivisors sixRad, ∑' p : Ideal 𝓔 × Ideal 𝓔, Φ (a₁, p) = 0 := by
    intro a₁ ha₁
    have : ∀ p : Ideal 𝓔 × Ideal 𝓔, Φ (a₁, p) = 0 := fun p => by
      simp only [hΦ]
      rw [ite_eq_right_iff]
      intro h
      exact absurd ((mem_idealDivisors sixRad_ne_bot).mpr h.1.1) ha₁
    simp [this]
  rw [tsum_eq_sum (s := idealDivisors sixRad) hzero1]
  refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
  have ha₁s : a₁ ∣ sixRad := (mem_idealDivisors sixRad_ne_bot).mp ha₁
  have hsum1 : Summable fun p : Ideal 𝓔 × Ideal 𝓔 => Φ (a₁, p) := hsum.prod_factor a₁
  rw [hsum1.tsum_prod' fun a => hsum1.prod_factor a]
  have hzero2 : ∀ a₂ ∉ A, ∑' v : Ideal 𝓔, Φ (a₁, a₂, v) = 0 := by
    intro a₂ ha₂
    have : ∀ v : Ideal 𝓔, Φ (a₁, a₂, v) = 0 := fun v => by
      simp only [hΦ]
      rw [ite_eq_right_iff]
      intro h
      exact absurd h.2 ha₂
    simp [this]
  rw [tsum_eq_sum (s := A) hzero2]
  refine Finset.sum_congr rfl fun a₂ ha₂ => ?_
  have hsupp2 : Function.support (fun v : Ideal 𝓔 => Φ (a₁, a₂, v)) ⊆ {v | v ≠ ⊥} := by
    intro v hv
    by_contra h
    simp only [Set.mem_ofPred_eq, not_not] at h
    exact hv (by simp only [hΦ]; rw [ite_eq_right_iff]; intro h'; exact absurd h h'.1.2.2)
  rw [← tsum_subtype_eq_of_support_subset hsupp2]
  refine tsum_congr fun v => ?_
  have hc : SquareTriple (a₁, a₂, v.1) ∧ a₂ ∈ A := ⟨⟨ha₁s, hA a₂ ha₂, v.2⟩, ha₂⟩
  simp only [hΦ, hc, and_self, ↓reduceIte]

end triples


section poisson

/-- The nonzero ideals. -/
local notation "NZ" => {v : Ideal 𝓔 // v ≠ ⊥}

lemma summable_norm_sqTransform (W : 𝓢(ℝ, ℂ)) {u : ℝ} (hu : 0 < u) :
    Summable fun j : NZ => ‖sqTransform W (u * absNorm j.1)‖ := by
  obtain ⟨C, hC0, hC⟩ := exists_sum_norm_sqTransform_le W 0
  refine summable_of_sum_le (fun _ => norm_nonneg _) (c := C / (u * 1) ^ (0 + 1) / u) fun S => ?_
  have := hC u hu 1 le_rfl S (fun v _ => one_le_absNorm v.2)
  rw [le_div_iff₀ hu, mul_comm]
  exact this

lemma sqrt_mul_sq_eq {x : ℝ} (hx : 0 < x) {n : ℝ} (hn : 0 ≤ n) :
    √(x * n ^ 2) = n / √(x⁻¹) := by
  rw [Real.sqrt_mul hx.le, Real.sqrt_sq hn, Real.sqrt_inv]
  have : 0 < √x := Real.sqrt_pos.mpr hx
  field_simp

open Classical in
/-- One term of the Poisson sum at `j = a₁ a₂ v²`. -/
lemma pair_term_eq (quad : DeloupTuraevTheorem1) (W : 𝓢(ℝ, ℂ)) {b c : Ideal 𝓔}
    (h : IsReducedPair b c) {X : ℝ} (hX : 0 < X) {a₁ a₂ v : Ideal 𝓔} (ha : a₁ * a₂ ≠ ⊥)
    (hv : v ≠ ⊥) :
    eisensteinQuadraticCharacter (b * c) (a₁ * a₂ * v ^ 2) *
        sqTransform W (X * absNorm (a₁ * a₂ * v ^ 2) / absNorm (b * c)) =
      eisensteinQuadraticCharacter (b * c) (a₁ * a₂) *
        (if IsCoprime v (b * c) then dualWeight W (absNorm v /
          √((absNorm (b * c) : ℝ) / (X * absNorm (a₁ * a₂)))) else 0) := by
  have hF : (0 : ℝ) < absNorm (b * c) := lt_of_lt_of_le one_pos (one_le_absNorm h.starred.1.1)
  have hNa : (0 : ℝ) < absNorm (a₁ * a₂) := lt_of_lt_of_le one_pos (one_le_absNorm ha)
  rw [map_mul, map_pow, pairCharacter_sq_eq_ite quad h hv, mul_assoc]
  split_ifs with hcop
  · rw [one_mul, dualWeight_apply, sqTransform]
    congr 2
    have e : X * (absNorm (a₁ * a₂ * v ^ 2) : ℝ) / absNorm (b * c) =
        (X * absNorm (a₁ * a₂) / absNorm (b * c)) * (absNorm v : ℝ) ^ 2 := by
      rw [map_mul, map_pow]; push_cast; ring
    rw [e, sqrt_mul_sq_eq (by positivity) (Nat.cast_nonneg _), inv_div]
  · simp


open Classical in
/-- Poisson summation [(E3)](../../../docs/gl-sieve/examples.md#eq-e3) for `Ψ = χ_{bc}`, split at `a₂ ∈ A`: the head is the dual sum, the tail is kept. -/
theorem tsum_poisson_dual (quad : DeloupTuraevTheorem1) (W : 𝓢(ℝ, ℂ)) {b c : Ideal 𝓔}
    (h : IsReducedPair b c) (hbc : b * c ≠ ⊤) {X : ℝ} (hX : 0 < X) (A : Finset (Ideal 𝓔))
    (hA : ∀ a ∈ A, Starred a) :
    ∑' a : NZ, eisensteinQuadraticCharacter (b * c) a.1 * W (absNorm a.1 / X) =
      ((X / √(absNorm (b * c) : ℝ) : ℝ) : ℂ) *
        (∑ a₁ ∈ idealDivisors sixRad, ∑ a₂ ∈ A, eisensteinQuadraticCharacter (b * c) (a₁ * a₂) *
            coprimeSum (dualWeight W) (b * c)
              (√((absNorm (b * c) : ℝ) / (X * absNorm (a₁ * a₂)))) +
          ∑' j : NZ, if (squareDecompEquiv j).1.2.1 ∈ A then 0 else
            eisensteinQuadraticCharacter (b * c) j.1 *
              sqTransform W (X * absNorm j.1 / absNorm (b * c))) := by
  set Ψ := eisensteinQuadraticCharacter (b * c) with hΨ
  obtain ⟨hray, htests, hsq⟩ := pair_poisson_hyps quad h hbc
  have hF : (0 : ℝ) < absNorm (b * c) := lt_of_lt_of_le one_pos (one_le_absNorm h.starred.1.1)
  have hΨ1 : ∀ a, ‖Ψ a‖ ≤ 1 := fun a => norm_familyEntry_le a (b * c)
  have hP := hasSum_ray_poisson W hray htests hbc hsq hX
  set G : NZ → ℂ := fun j => Ψ j.1 * sqTransform W (X * absNorm j.1 / absNorm (b * c)) with hG
  have hGs : Summable G := by
    have := summable_norm_sqTransform W (div_pos hX hF)
    refine Summable.of_norm_bounded this fun j => ?_
    rw [hG]
    simp only [norm_mul, mul_div_right_comm X]
    exact mul_le_of_le_one_left (norm_nonneg _) (hΨ1 _)
  set hd : NZ → Prop := fun j => (squareDecompEquiv j).1.2.1 ∈ A with hhd
  have hsplit : ∑' j, G j = ∑' j, (if hd j then G j else 0) +
      ∑' j, (if hd j then 0 else G j) := by
    have h1 : Summable fun j => if hd j then G j else 0 :=
      Summable.of_norm_bounded hGs.norm fun j => by split_ifs <;> simp
    have h2 : Summable fun j => if hd j then 0 else G j :=
      Summable.of_norm_bounded hGs.norm fun j => by split_ifs <;> simp
    rw [← h1.tsum_add h2]
    refine tsum_congr fun j => ?_
    split_ifs <;> simp
  have hpos : (((absNorm (b * c) : ℕ) : ℂ)) = (√(absNorm (b * c) : ℝ) : ℂ) *
      (√(absNorm (b * c) : ℝ) : ℂ) := by
    exact_mod_cast (Real.mul_self_sqrt (Nat.cast_nonneg _)).symm
  have hsqrt : (√(absNorm (b * c) : ℝ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hF).ne'
  have hlead : (X : ℂ) / (absNorm (b * c) : ℂ) * (√(absNorm (b * c) : ℝ) : ℂ) =
      ((X / √(absNorm (b * c) : ℝ) : ℝ) : ℂ) := by
    have : (√(absNorm (b * c) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hsqrt
    rw [hpos]
    push_cast
    field_simp
  have hT : ∑' a : NZ, Ψ a.1 * W (absNorm a.1 / X) =
      ((X / √(absNorm (b * c) : ℝ) : ℝ) : ℂ) * ∑' j, G j := by
    rw [hP.tsum_eq, rayGauss_pair quad h hbc, ← hlead]
  set H : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔 → ℂ := fun t => Ψ (t.1 * t.2.1 * t.2.2 ^ 2) *
    sqTransform W (X * absNorm (t.1 * t.2.1 * t.2.2 ^ 2) / absNorm (b * c)) with hH
  have hHG : ∀ t : {t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔 // SquareTriple t},
      H t.1 = G (squareDecompEquiv.symm t) := fun t => by
    simp only [hH, hG, squareDecompEquiv_symm_apply]
  have hHs : Summable fun t : {t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔 // SquareTriple t} => H t.1 := by
    have := (squareDecompEquiv.symm.summable_iff (f := G)).mpr hGs
    exact this.congr fun t => (hHG t).symm
  have hhead : ∑' j, (if hd j then G j else 0) =
      ∑ a₁ ∈ idealDivisors sixRad, ∑ a₂ ∈ A, Ψ (a₁ * a₂) *
        coprimeSum (dualWeight W) (b * c)
          (√((absNorm (b * c) : ℝ) / (X * absNorm (a₁ * a₂)))) := by
    rw [← squareDecompEquiv.symm.tsum_eq]
    have e1 : ∀ t : {t : Ideal 𝓔 × Ideal 𝓔 × Ideal 𝓔 // SquareTriple t},
        (if hd (squareDecompEquiv.symm t) then G (squareDecompEquiv.symm t) else 0) =
          if t.1.2.1 ∈ A then H t.1 else 0 := fun t => by
      simp only [hhd, Equiv.apply_symm_apply, hHG]
    simp_rw [e1]
    rw [tsum_squareTriple_head A hA H hHs]
    refine Finset.sum_congr rfl fun a₁ ha₁ => Finset.sum_congr rfl fun a₂ ha₂ => ?_
    have ha : a₁ * a₂ ≠ ⊥ := mul_ne_zero (ne_bot_of_mem_idealDivisors sixRad_ne_bot ha₁)
      (hA a₂ ha₂).1.1
    rw [coprimeSum, ← tsum_mul_left]
    refine tsum_congr fun v => ?_
    exact pair_term_eq quad W h hX ha v.2
  rw [hT, hsplit, hhead]

end poisson

section blocks

open Classical in
/-- The dual terms of a block combine to the cutoff expansion at each `(e, a₁, a₂)`. -/
lemma BlockData.dual_combo_eq (D : BlockData) (b c : Ideal 𝓔) :
    D.mainDual b c - D.errOne b c - D.errTwo b c + D.errThree b c =
      ∑ e ∈ idealDivisors (sixRad * D.g), ∑ a₁ ∈ idealDivisors sixRad, ∑ a₂ ∈ D.rows,
        D.dualCoeff b c e a₁ a₂ * cutExpansion (dualWeight D.W) (b * c)
          (D.dualV b c e a₁ a₂) (D.dualV₀ e / (5 * D.S)) (2 * D.dualV₀ e * D.S) D.L := by
  simp only [BlockData.mainDual, BlockData.errOne, BlockData.errTwo, BlockData.errThree,
    BlockData.dualSum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun a₁ _ =>
    Finset.sum_congr rfl fun a₂ _ => ?_
  rw [cutExpansion]
  simp only [Finset.sum_filter, ite_true]
  rw [← mul_sub, ← mul_sub, ← mul_add]
  congr 1
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun d _ => ?_
  split_ifs <;> ring


/-- The `(e, a₁, a₂)` term of the dual expansion of block `i`. -/
def dualTermAt (W : 𝓢(ℝ, ℂ)) (M N K δ : ℝ) (g b c : Ideal 𝓔) (i : ℕ) (e a₁ a₂ : Ideal 𝓔) : ℂ :=
  (block W M N K δ g i).dualCoeff b c e a₁ a₂ *
    cutExpansion (dualWeight W) (b * c) ((block W M N K δ g i).dualV b c e a₁ a₂)
      ((block W M N K δ g i).dualV₀ e / (5 * (block W M N K δ g i).S))
      (2 * (block W M N K δ g i).dualV₀ e * (block W M N K δ g i).S) (block W M N K δ g i).L

/-- The block index of a row `a₂`: `i` with `2^i < N a₂ ≤ 2^(i+1)` (and `i = 0` for `N a₂ = 1`). -/
def rowIndex (a : Ideal 𝓔) : ℕ := Nat.size (absNorm a - 1) - 1

/-- The `(e, a₁, a₂)` term of the dual expansion of the block containing `a₂`. -/
def dualTerm (W : 𝓢(ℝ, ℂ)) (M N K δ : ℝ) (g b c e a₁ a₂ : Ideal 𝓔) : ℂ :=
  dualTermAt W M N K δ g b c (rowIndex a₂) e a₁ a₂

/-- Summed over the blocks, the dual terms are the sum of `dualTerm` over all rows. -/
lemma sum_blocks_dual_combo (W : 𝓢(ℝ, ℂ)) (M N K δ : ℝ) (g : Ideal 𝓔) (hK : 1 ≤ K)
    (b c : Ideal 𝓔) :
    ∑ i ∈ range (Nat.size ⌊K⌋₊), ((block W M N K δ g i).mainDual b c -
        (block W M N K δ g i).errOne b c - (block W M N K δ g i).errTwo b c +
        (block W M N K δ g i).errThree b c) =
      ∑ e ∈ idealDivisors (sixRad * g), ∑ a₁ ∈ idealDivisors sixRad,
        ∑ a₂ ∈ sieveIdeals (span {72}) K, dualTerm W M N K δ g b c e a₁ a₂ := by
  have e : ∀ i ∈ range (Nat.size ⌊K⌋₊), ((block W M N K δ g i).mainDual b c -
        (block W M N K δ g i).errOne b c - (block W M N K δ g i).errTwo b c +
        (block W M N K δ g i).errThree b c) =
      ∑ e ∈ idealDivisors (sixRad * g), ∑ a₁ ∈ idealDivisors sixRad,
        ∑ a₂ ∈ (block W M N K δ g i).rows, dualTermAt W M N K δ g b c i e a₁ a₂ :=
    fun i _ => BlockData.dual_combo_eq (block W M N K δ g i) b c
  refine (Finset.sum_congr rfl e).trans ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [← sum_range_rows W M N K δ g hK (fun a₂ => dualTerm W M N K δ g b c e a₁ a₂)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a₂ ha₂ => ?_
  have hi : rowIndex a₂ = i := (Finset.mem_filter.mp ha₂).2
  simp only [dualTerm, hi]

open Classical in
/-- The part of the Poisson sum with `N a₂ > K`, at scale `X = M / N e`. -/
def dualTail (W : 𝓢(ℝ, ℂ)) (M K : ℝ) (b c e : Ideal 𝓔) : ℂ :=
  ∑' j : {j : Ideal 𝓔 // j ≠ ⊥}, if (squareDecompEquiv j).1.2.1 ∈ sieveIdeals (span {72}) K
    then 0 else eisensteinQuadraticCharacter (b * c) j.1 *
      sqTransform W (M / absNorm e * absNorm j.1 / absNorm (b * c))

lemma dualV_eq (D : BlockData) {b c e : Ideal 𝓔} (a₁ a₂ : Ideal 𝓔) (hM : 0 < D.M)
    (he : e ≠ ⊥) (ha : a₁ * a₂ ≠ ⊥) :
    D.dualV b c e a₁ a₂ =
      √((absNorm (b * c) : ℝ) / (D.M / absNorm e * absNorm (a₁ * a₂))) := by
  have h1 : (0 : ℝ) < absNorm e := lt_of_lt_of_le one_pos (one_le_absNorm he)
  have h2 : (0 : ℝ) < absNorm (a₁ * a₂) := lt_of_lt_of_le one_pos (one_le_absNorm ha)
  unfold BlockData.dualV
  congr 1
  simp only [map_mul, Nat.cast_mul]
  field_simp

lemma dualCoeff_eq (D : BlockData) {b c e : Ideal 𝓔} (a₁ a₂ : Ideal 𝓔)
    (he : e ≠ ⊥) (hbc : b * c ≠ ⊥) :
    D.dualCoeff b c e a₁ a₂ = mu e * (eisensteinQuadraticCharacter (b * c) e *
      ((((D.M / absNorm e / √(absNorm (b * c) : ℝ) : ℝ)) : ℂ) *
        eisensteinQuadraticCharacter (b * c) (a₁ * a₂))) := by
  have h1 : (0 : ℝ) < absNorm e := lt_of_lt_of_le one_pos (one_le_absNorm he)
  have h2 : (0 : ℝ) < absNorm (b * c) := lt_of_lt_of_le one_pos (one_le_absNorm hbc)
  have h3 : (0 : ℝ) < √(absNorm (b * c) : ℝ) := Real.sqrt_pos.mpr h2
  unfold BlockData.dualCoeff
  have h4 : (√(absNorm (b * c) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h3.ne'
  have h5 : (absNorm e : ℂ) ≠ 0 := by exact_mod_cast h1.ne'
  have h6 : ((absNorm b * absNorm c : ℕ) : ℝ) = absNorm (b * c) := by
    rw [map_mul]
  rw [h6]
  push_cast
  field_simp

open Classical in
/-- The complete row sum minus the block expansion: the `a₂ ≤ K` remainders and the tail. -/
theorem completeRowSum_sub_blocks (quad : DeloupTuraevTheorem1) {W : 𝓢(ℝ, ℂ)}
    (hW : IsSieveWeight W) {M N K δ : ℝ} (hM : 0 < M) (hK : 1 ≤ K) {g b c : Ideal 𝓔}
    (hg : Starred g) (h : IsReducedPair b c) (hbc : b * c ≠ ⊤) :
    completeRowSum W M g b c - ∑ i ∈ range (Nat.size ⌊K⌋₊),
        ((block W M N K δ g i).mainDual b c - (block W M N K δ g i).errOne b c -
          (block W M N K δ g i).errTwo b c + (block W M N K δ g i).errThree b c) =
      ∑ e ∈ idealDivisors (sixRad * g), ∑ a₁ ∈ idealDivisors sixRad,
        ∑ a₂ ∈ sieveIdeals (span {72}) K,
          (block W M N K δ g (rowIndex a₂)).dualCoeff b c e a₁ a₂ *
            (coprimeSum (dualWeight W) (b * c)
              ((block W M N K δ g (rowIndex a₂)).dualV b c e a₁ a₂) -
            cutExpansion (dualWeight W) (b * c)
              ((block W M N K δ g (rowIndex a₂)).dualV b c e a₁ a₂)
              ((block W M N K δ g (rowIndex a₂)).dualV₀ e /
                (5 * (block W M N K δ g (rowIndex a₂)).S))
              (2 * (block W M N K δ g (rowIndex a₂)).dualV₀ e *
                (block W M N K δ g (rowIndex a₂)).S)
              (block W M N K δ g (rowIndex a₂)).L) +
      ∑ e ∈ idealDivisors (sixRad * g), mu e * (eisensteinQuadraticCharacter (b * c) e *
        ((((M / absNorm e / √(absNorm (b * c) : ℝ) : ℝ)) : ℂ) * dualTail W M K b c e)) := by
  have hsg : Squarefree (sixRad * g) := squarefree_mul_iff.mpr
    ⟨(isCoprime_sixRad hg.1).symm.isRelPrime, sixRad_squarefree, hg.2⟩
  have hsg0 : sixRad * g ≠ ⊥ := hsg.ne_zero
  have hbc0 : b * c ≠ ⊥ := mul_ne_zero h.left.1.1 h.right.1.1
  rw [completeRowSum_eq hW hM hg b c, sum_blocks_dual_combo W M N K δ g hK b c,
    ← Finset.sum_sub_distrib]
  have hE : ∀ e ∈ idealDivisors (sixRad * g),
      mu e * (eisensteinQuadraticCharacter (b * c) e * ∑' a : {v : Ideal 𝓔 // v ≠ ⊥},
        eisensteinQuadraticCharacter (b * c) a.1 * W (absNorm a.1 / (M / absNorm e))) -
        ∑ a₁ ∈ idealDivisors sixRad, ∑ a₂ ∈ sieveIdeals (span {72}) K,
          dualTerm W M N K δ g b c e a₁ a₂ =
      ∑ a₁ ∈ idealDivisors sixRad, ∑ a₂ ∈ sieveIdeals (span {72}) K,
        (block W M N K δ g (rowIndex a₂)).dualCoeff b c e a₁ a₂ *
          (coprimeSum (dualWeight W) (b * c)
            ((block W M N K δ g (rowIndex a₂)).dualV b c e a₁ a₂) -
          cutExpansion (dualWeight W) (b * c)
            ((block W M N K δ g (rowIndex a₂)).dualV b c e a₁ a₂)
            ((block W M N K δ g (rowIndex a₂)).dualV₀ e /
              (5 * (block W M N K δ g (rowIndex a₂)).S))
            (2 * (block W M N K δ g (rowIndex a₂)).dualV₀ e *
              (block W M N K δ g (rowIndex a₂)).S)
            (block W M N K δ g (rowIndex a₂)).L) +
      mu e * (eisensteinQuadraticCharacter (b * c) e *
        ((((M / absNorm e / √(absNorm (b * c) : ℝ) : ℝ)) : ℂ) * dualTail W M K b c e)) := by
    intro e he
    have he0 := ne_bot_of_mem_idealDivisors hsg0 he
    have hX : 0 < M / (absNorm e : ℝ) :=
      div_pos hM (lt_of_lt_of_le one_pos (one_le_absNorm he0))
    rw [tsum_poisson_dual quad W h hbc hX (sieveIdeals (span {72}) K)
      fun a ha => starred_of_mem_sieveIdeals' ha]
    unfold dualTail
    simp only [mul_add, Finset.mul_sum]
    rw [add_sub_right_comm]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a₁ ha₁ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a₂ ha₂ => ?_
    have ha : a₁ * a₂ ≠ ⊥ := mul_ne_zero (ne_bot_of_mem_idealDivisors sixRad_ne_bot ha₁)
      (starred_of_mem_sieveIdeals' ha₂).1.1
    have hV : (block W M N K δ g (rowIndex a₂)).dualV b c e a₁ a₂ =
        √((absNorm (b * c) : ℝ) / (M / absNorm e * absNorm (a₁ * a₂))) :=
      dualV_eq (block W M N K δ g (rowIndex a₂)) (b := b) (c := c) a₁ a₂ hM he0 ha
    have hC : (block W M N K δ g (rowIndex a₂)).dualCoeff b c e a₁ a₂ =
        mu e * (eisensteinQuadraticCharacter (b * c) e *
          ((((M / absNorm e / √(absNorm (b * c) : ℝ) : ℝ)) : ℂ) *
            eisensteinQuadraticCharacter (b * c) (a₁ * a₂))) :=
      dualCoeff_eq (block W M N K δ g (rowIndex a₂)) (b := b) (c := c) a₁ a₂ he0 hbc0
    simp only [dualTerm, dualTermAt, hV, hC]
    ring
  rw [Finset.sum_congr rfl hE, Finset.sum_add_distrib]

end blocks

section tail

/-- The nonzero ideals. -/
local notation "NZ" => {v : Ideal 𝓔 // v ≠ ⊥}

open Classical in
/-- A pointwise-dominated sum of norms over ideals of norm `≥ T` decays like `(uT)^{-n-1}`. -/
lemma exists_tsum_norm_tail_le (f : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ u : ℝ, 0 < u → ∀ T : ℝ, 1 ≤ T → ∀ G : NZ → ℂ,
      (∀ j, ‖G j‖ ≤ if T ≤ (absNorm j.1 : ℝ) then ‖sqTransform f (u * absNorm j.1)‖ else 0) →
      ‖∑' j, G j‖ ≤ C / (u * T) ^ (n + 1) / u := by
  obtain ⟨C, hC0, hC⟩ := exists_sum_norm_sqTransform_le f n
  refine ⟨C, hC0, fun u hu T hT G hG => ?_⟩
  have hbound : ∀ S : Finset NZ, ∑ j ∈ S, ‖G j‖ ≤ C / (u * T) ^ (n + 1) / u := fun S => by
    rw [le_div_iff₀ hu, mul_comm]
    have h := hC u hu T hT (S.filter fun j => T ≤ (absNorm j.1 : ℝ))
      fun v hv => (Finset.mem_filter.mp hv).2
    refine le_trans ?_ h
    gcongr
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    exact hG j
  have hsn : Summable fun j => ‖G j‖ := summable_of_sum_le (fun _ => norm_nonneg _) hbound
  exact (norm_tsum_le_tsum_norm hsn).trans (hsn.tsum_le_of_sum_le hbound)

lemma isCoprime_seventyTwo_of_starred {a : Ideal 𝓔} (ha : Starred a) :
    IsCoprime a (span {(72 : 𝓔)}) := by
  have := ha.1.2.pow_right (n := 3)
  refine this.of_isCoprime_of_dvd_right ?_
  rw [Ideal.span_singleton_pow]
  exact span_singleton_dvd_span_singleton_iff_dvd.mpr ⟨3, by norm_num⟩

/-- A column outside the head has `N j > K`. -/
lemma le_absNorm_of_not_mem_head (K : ℝ) (j : NZ)
    (h : (squareDecompEquiv j).1.2.1 ∉ sieveIdeals (span {72}) K) : K ≤ absNorm j.1 := by
  set t := squareDecompEquiv j with ht
  have hj : (j : Ideal 𝓔) = t.1.1 * t.1.2.1 * t.1.2.2 ^ 2 := by
    have := squareDecompEquiv_symm_apply t
    rw [ht, Equiv.symm_apply_apply] at this
    exact this
  have hst : SquareTriple t.1 := t.2
  have hK : K < absNorm t.1.2.1 := by
    by_contra hle
    exact h (mem_sieveIdeals'.mpr ⟨not_lt.mp hle, hst.2.1.2,
      isCoprime_seventyTwo_of_starred hst.2.1⟩)
  have h1 : (1 : ℝ) ≤ absNorm t.1.1 := one_le_absNorm hst.ne_bot_fst
  have h2 : (1 : ℝ) ≤ absNorm t.1.2.2 := one_le_absNorm hst.2.2
  have h3 : (1 : ℝ) ≤ absNorm t.1.2.1 := one_le_absNorm hst.2.1.1.1
  have e : (absNorm j.1 : ℝ) = absNorm t.1.1 * absNorm t.1.2.1 * (absNorm t.1.2.2) ^ 2 := by
    rw [hj]; simp only [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow]
  rw [e]
  have h4 : (1 : ℝ) ≤ absNorm t.1.1 * (absNorm t.1.2.2) ^ 2 := by nlinarith
  nlinarith

open Classical in
lemma exists_norm_dualTail_le (W : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ (M K : ℝ) (b c e : Ideal 𝓔), 1 ≤ K → 0 < M → b * c ≠ ⊥ → e ≠ ⊥ →
      ‖dualTail W M K b c e‖ ≤ C / (M / absNorm e / absNorm (b * c) * K) ^ (n + 1) /
        (M / absNorm e / absNorm (b * c)) := by
  obtain ⟨C, hC0, hC⟩ := exists_tsum_norm_tail_le W n
  refine ⟨C, hC0, fun M K b c e hK hM hbc he => ?_⟩
  have hF : (0 : ℝ) < absNorm (b * c) := lt_of_lt_of_le one_pos (one_le_absNorm hbc)
  have hNe : (0 : ℝ) < absNorm e := lt_of_lt_of_le one_pos (one_le_absNorm he)
  have hu : 0 < M / absNorm e / absNorm (b * c) := by positivity
  refine hC _ hu K hK _ fun j => ?_
  by_cases hd : (squareDecompEquiv j).1.2.1 ∈ sieveIdeals (span {72}) K
  · simp only [hd, ↓reduceIte, norm_zero]
    split_ifs <;> simp
  · simp only [hd, ↓reduceIte, le_absNorm_of_not_mem_head K j hd]
    rw [norm_mul]
    have h1 : ‖eisensteinQuadraticCharacter (b * c) j.1‖ ≤ 1 := norm_familyEntry_le _ _
    have : M / (absNorm e : ℝ) * absNorm j.1 / absNorm (b * c) =
        M / absNorm e / absNorm (b * c) * absNorm j.1 := by ring
    rw [this]
    exact mul_le_of_le_one_left (norm_nonneg _) h1

/-- The arithmetic of the tail: one outer term is at most `C N² / (M N)⁴`. -/
lemma tail_arith {Ct ν M N K Ne F : ℝ} (hCt : 0 ≤ Ct) {n : ℕ} (hν : 0 < ν) (hM : 1 ≤ M)
    (hN : 1 ≤ N) (hn : 4 ≤ ν * (n + 1)) (hlow : N ^ 2 / M * (M * N) ^ ν ≤ K)
    (hNe : 0 < Ne) (hF : 0 < F) (hNF : Ne * F ≤ 48 * N ^ 2) :
    M * (Ct / (M / Ne / F * K) ^ (n + 1) / (M / Ne / F)) ≤
      Ct * 48 ^ (n + 2) * N ^ 2 / (M * N) ^ 4 := by
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hx : 1 ≤ M * N := by nlinarith
  have hx0 : 0 < M * N := by linarith
  set u := M / Ne / F with hu
  have hu0 : 0 < u := by positivity
  have hQ : 1 ≤ (M * N) ^ ν := Real.one_le_rpow hx hν.le
  have huK : (M * N) ^ ν / 48 ≤ u * K := by
    have h1 : N ^ 2 * (M * N) ^ ν ≤ K * M := by
      have := mul_le_mul_of_nonneg_right hlow hM0.le
      have e : N ^ 2 / M * (M * N) ^ ν * M = N ^ 2 * (M * N) ^ ν := by field_simp
      linarith
    rw [hu, div_div, div_mul_eq_mul_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_pos hNe hF]
  have hq : 0 < (M * N) ^ ν / 48 := by positivity
  have hpow : ((M * N) ^ ν / 48) ^ (n + 1) ≤ (u * K) ^ (n + 1) := pow_le_pow_left₀ hq.le huK _
  have hx4 : (M * N) ^ 4 ≤ ((M * N) ^ ν) ^ (n + 1) := by
    calc (M * N) ^ 4 = (M * N) ^ ((4 : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (M * N) ^ (ν * ((n + 1 : ℕ) : ℝ)) := by
          apply Real.rpow_le_rpow_of_exponent_le hx
          push_cast; linarith
      _ = ((M * N) ^ ν) ^ (n + 1) := by rw [Real.rpow_mul hx0.le, Real.rpow_natCast]
  have h48 : (0 : ℝ) < 48 ^ (n + 1) := by positivity
  have hlow2 : (M * N) ^ 4 / 48 ^ (n + 1) ≤ (u * K) ^ (n + 1) := by
    refine le_trans ?_ hpow
    rw [div_pow, div_le_div_iff_of_pos_right h48]
    exact hx4
  have hlow3 : 0 < (M * N) ^ 4 / 48 ^ (n + 1) := by positivity
  have hinv : 1 / u ≤ 48 * N ^ 2 / M := by
    have e : 1 / u = Ne * F / M := by rw [hu]; field_simp
    rw [e, div_le_div_iff_of_pos_right hM0]
    exact hNF
  calc M * (Ct / (u * K) ^ (n + 1) / u)
      = M * (Ct / (u * K) ^ (n + 1)) * (1 / u) := by ring
    _ ≤ M * (Ct / ((M * N) ^ 4 / 48 ^ (n + 1))) * (48 * N ^ 2 / M) := by
        gcongr
    _ = Ct * 48 ^ (n + 2) * N ^ 2 / (M * N) ^ 4 := by
        field_simp
        ring

lemma card_idealDivisors_le_of {K₀ : ℝ}
    (hK₀ : ∀ x : ℝ, 1 ≤ x → ((idealsLe x).card : ℝ) ≤ K₀ * x) {n : Ideal 𝓔} (hn : n ≠ ⊥) :
    ((idealDivisors n).card : ℝ) ≤ K₀ * absNorm n := by
  classical
  refine le_trans ?_ (hK₀ _ (one_le_absNorm hn))
  exact_mod_cast Finset.card_le_card (Finset.filter_subset _ _)

lemma absNorm_le_real_of_dvd {e m : Ideal 𝓔} (hm : m ≠ ⊥) (h : e ∣ m) :
    (absNorm e : ℝ) ≤ absNorm m := by
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (by rw [Ne, absNorm_eq_zero_iff]; exact hm))
    (map_dvd absNorm h)

/-- Norm facts on a supported pair. -/
lemma SupportedPair.norm_facts {N : ℝ} {g b c : Ideal 𝓔} (h : SupportedPair N g b c)
    (hP : 1 ≤ N / absNorm g) :
    1 ≤ (absNorm g : ℝ) ∧ (absNorm g : ℝ) ≤ N ∧ N / absNorm g ≤ N ∧
      (absNorm g : ℝ) * (absNorm (b * c)) ≤ 4 * N ^ 2 / absNorm g := by
  have hg1 : (1 : ℝ) ≤ absNorm g := one_le_absNorm h.starred.1.1
  have hg0 : (0 : ℝ) < absNorm g := by linarith
  have hgN : (absNorm g : ℝ) ≤ N := by
    rw [le_div_iff₀ hg0] at hP; nlinarith
  have hPN : N / absNorm g ≤ N := div_le_self (by linarith) hg1
  refine ⟨hg1, hgN, hPN, ?_⟩
  have := (h.norm_prod_bounds hP).2
  rw [le_div_iff₀ hg0]
  calc (absNorm g : ℝ) * absNorm (b * c) * absNorm g
      ≤ absNorm g * (4 * (N / absNorm g) ^ 2) * absNorm g := by gcongr
    _ = 4 * N ^ 2 := by field_simp

theorem exists_norm_tailSum_le (W : 𝓢(ℝ, ℂ)) {ν : ℝ} (hν : 0 < ν) :
    ∃ C ≥ (0 : ℝ), ∀ M N K : ℝ, InWindow ν M N K → ∀ g b c : Ideal 𝓔, 1 ≤ N / absNorm g →
      SupportedPair N g b c →
      ‖∑ e ∈ idealDivisors (sixRad * g), mu e * (eisensteinQuadraticCharacter (b * c) e *
        ((((M / absNorm e / √(absNorm (b * c) : ℝ) : ℝ)) : ℂ) * dualTail W M K b c e))‖ ≤
        C / (2 * M * N) := by
  obtain ⟨K₀, hK₀⟩ := exists_card_idealsLe_le
  set n : ℕ := ⌈4 / ν⌉₊ with hn
  have hn4 : 4 ≤ ν * (n + 1) := by
    have h1 : 4 / ν ≤ n := Nat.le_ceil _
    rw [div_le_iff₀ hν] at h1
    nlinarith
  obtain ⟨Ct, hCt0, hCt⟩ := exists_norm_dualTail_le W n
  set k₀ := max K₀ 0 with hk₀
  have hk₀0 : 0 ≤ k₀ := le_max_right _ _
  have hK₀' : ∀ x : ℝ, 1 ≤ x → ((idealsLe x).card : ℝ) ≤ k₀ * x := fun x hx =>
    (hK₀ x hx).trans (by gcongr; exact le_max_left _ _)
  refine ⟨2 * (12 * k₀ * Ct * 48 ^ (n + 2)), by positivity, fun M N K hwin g b c hP hsup => ?_⟩
  obtain ⟨hM, hN, hK, hlow, hup⟩ := hwin
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hx : 1 ≤ M * N := by nlinarith
  obtain ⟨hg1, hgN, hPN, hgF⟩ := hsup.norm_facts hP
  have hbc := hsup.ne_top hP
  have hbc0 : b * c ≠ ⊥ := mul_ne_zero hsup.pair.left.1.1 hsup.pair.right.1.1
  have hF1 := hsup.one_le_norm_prod hP
  have hsg : Squarefree (sixRad * g) := squarefree_mul_iff.mpr
    ⟨(isCoprime_sixRad hsup.starred.1).symm.isRelPrime, sixRad_squarefree, hsup.starred.2⟩
  have hsg0 : sixRad * g ≠ ⊥ := hsg.ne_zero
  have hper : ∀ e ∈ idealDivisors (sixRad * g),
      ‖mu e * (eisensteinQuadraticCharacter (b * c) e *
        ((((M / absNorm e / √(absNorm (b * c) : ℝ) : ℝ)) : ℂ) * dualTail W M K b c e))‖ ≤
        Ct * 48 ^ (n + 2) * N ^ 2 / (M * N) ^ 4 := by
    intro e he
    have he0 := ne_bot_of_mem_idealDivisors hsg0 he
    have hNe1 : (1 : ℝ) ≤ absNorm e := one_le_absNorm he0
    have hNe : (absNorm e : ℝ) ≤ 12 * absNorm g := by
      have := absNorm_le_real_of_dvd hsg0 ((mem_idealDivisors hsg0).mp he)
      rw [map_mul, absNorm_sixRad] at this
      push_cast at this
      exact this
    have hNF : (absNorm e : ℝ) * absNorm (b * c) ≤ 48 * N ^ 2 := by
      calc (absNorm e : ℝ) * absNorm (b * c) ≤ 12 * absNorm g * absNorm (b * c) := by gcongr
        _ = 12 * (absNorm g * absNorm (b * c)) := by ring
        _ ≤ 12 * (4 * N ^ 2 / absNorm g) := by gcongr
        _ ≤ 12 * (4 * N ^ 2 / 1) := by gcongr
        _ = 48 * N ^ 2 := by ring
    have hsq : (1 : ℝ) ≤ √(absNorm (b * c) : ℝ) := by
      rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt hF1
    have hcoef : M / (absNorm e : ℝ) / √(absNorm (b * c) : ℝ) ≤ M := by
      calc M / (absNorm e : ℝ) / √(absNorm (b * c) : ℝ) ≤ M / 1 / 1 := by gcongr
        _ = M := by simp
    have hcoef0 : 0 ≤ M / (absNorm e : ℝ) / √(absNorm (b * c) : ℝ) := by positivity
    have hΨ : ‖eisensteinQuadraticCharacter (b * c) e‖ ≤ 1 := norm_familyEntry_le _ _
    have hmu := norm_mu_le e
    have htail := hCt M K b c e hK hM0 hbc0 he0
    have harith := tail_arith hCt0 hν hM hN hn4 hlow
      (lt_of_lt_of_le one_pos hNe1) (lt_of_lt_of_le one_pos hF1) hNF
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoef0]
    calc ‖mu e‖ * (‖eisensteinQuadraticCharacter (b * c) e‖ *
          (M / (absNorm e : ℝ) / √(absNorm (b * c) : ℝ) * ‖dualTail W M K b c e‖))
        ≤ 1 * (1 * (M * (Ct / (M / absNorm e / absNorm (b * c) * K) ^ (n + 1) /
            (M / absNorm e / absNorm (b * c))))) := by gcongr
      _ ≤ _ := by rw [one_mul, one_mul]; exact harith
  have hcard : ((idealDivisors (sixRad * g)).card : ℝ) ≤ 12 * k₀ * N := by
    refine (card_idealDivisors_le_of hK₀' hsg0).trans ?_
    rw [map_mul, absNorm_sixRad]
    push_cast
    calc k₀ * (12 * (absNorm g : ℝ)) ≤ k₀ * (12 * N) := by gcongr
      _ = 12 * k₀ * N := by ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hper).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]
  calc ((idealDivisors (sixRad * g)).card : ℝ) * (Ct * 48 ^ (n + 2) * N ^ 2 / (M * N) ^ 4)
      ≤ (12 * k₀ * N) * (Ct * 48 ^ (n + 2) * N ^ 2 / (M * N) ^ 4) := by gcongr
    _ = 12 * k₀ * Ct * 48 ^ (n + 2) * (N ^ 3 / (M * N) ^ 4) := by ring
    _ ≤ 12 * k₀ * Ct * 48 ^ (n + 2) * (1 / (M * N)) := by
        have h3 : N ^ 3 ≤ (M * N) ^ 3 := pow_le_pow_left₀ hN0.le (by nlinarith) _
        have h4 : N ^ 3 / (M * N) ^ 4 ≤ 1 / (M * N) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos (mul_pos hM0 hN0) 3]
        exact mul_le_mul_of_nonneg_left h4 (by positivity)
    _ = 2 * (12 * k₀ * Ct * 48 ^ (n + 2)) / (2 * M * N) := by field_simp

end tail

section params

/-- The cut-off conditions following [§4, (11)](../../../docs/gl-sieve/report.md#eq-11) at the block scales: `V₀ / 5 ≤ V ≤ 2 V₀`. -/
lemma dual_params {P F B M Ne Na S V V₀ : ℝ} (hP : 0 < P) (hF1 : P ^ 2 < F)
    (hF2 : F ≤ 4 * P ^ 2) (hB : 1 ≤ B) (hNa1 : B ≤ Na) (hNa2 : Na ≤ 24 * B) (hNe : 1 ≤ Ne)
    (hM : 0 < M) (hS : 1 ≤ S) (hV : V = √(Ne * F / M / Na))
    (hV₀ : V₀ = P * √Ne / √(B * M)) :
    0 < V ∧ 0 < V₀ / (5 * S) ∧ V₀ / (5 * S) * S ≤ V ∧ V * S ≤ 2 * V₀ * S ∧
      S * (2 * V₀ * S) ≤ 100 * S ^ 2 * V := by
  have hB0 : 0 < B := by linarith
  have hNe0 : 0 < Ne := by linarith
  have hNa0 : 0 < Na := by linarith
  have hF0 : 0 < F := lt_of_le_of_lt (sq_nonneg P) hF1
  have hS0 : 0 < S := by linarith
  have hV0 : 0 < V := by rw [hV]; positivity
  set r0 : ℝ := P ^ 2 * Ne / (B * M) with hr0
  have hV₀' : V₀ = √r0 := by
    rw [hV₀, hr0, Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hP.le]
  have hV₀0 : 0 < V₀ := by rw [hV₀']; positivity
  have h2 : V ≤ 2 * V₀ := by
    have : (2 : ℝ) * √r0 = √(4 * r0) := by
      rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hV₀', this, hV]
    apply Real.sqrt_le_sqrt
    rw [hr0, div_div, div_le_iff₀ (by positivity)]
    have : 4 * (P ^ 2 * Ne / (B * M)) * (M * Na) = 4 * P ^ 2 * Ne * Na / B := by
      field_simp
    rw [this, le_div_iff₀ hB0]
    have h := mul_le_mul hF2 hNa1 hB0.le (by positivity)
    nlinarith [mul_le_mul_of_nonneg_left h hNe0.le]
  have h5 : V₀ ≤ 5 * V := by
    have : (5 : ℝ) * V = √(25 * (Ne * F / M / Na)) := by
      rw [Real.sqrt_mul (by norm_num), show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num), hV]
    rw [this, hV₀']
    apply Real.sqrt_le_sqrt
    rw [hr0, div_le_iff₀ (by positivity)]
    have : 25 * (Ne * F / M / Na) * (B * M) = 25 * Ne * F * B / Na := by
      field_simp
    rw [this, le_div_iff₀ hNa0]
    have h := mul_le_mul hF1.le hNa2 hNa0.le hF0.le
    nlinarith [mul_le_mul_of_nonneg_left h hNe0.le, mul_pos hNe0 hF0, mul_pos hF0 hB0,
      mul_pos (mul_pos hNe0 hF0) hB0]
  refine ⟨hV0, by positivity, ?_, ?_, ?_⟩
  · have : V₀ / (5 * S) * S = V₀ / 5 := by field_simp
    rw [this]; linarith
  · nlinarith
  · nlinarith [mul_pos hS0 hS0]

lemma norm_dualCoeff_le (D : BlockData) {b c e : Ideal 𝓔} (a₁ a₂ : Ideal 𝓔)
    (hM : 0 < D.M) (he : e ≠ ⊥) (hbc : b * c ≠ ⊥) : ‖D.dualCoeff b c e a₁ a₂‖ ≤ D.M := by
  rw [dualCoeff_eq D a₁ a₂ he hbc, norm_mul, norm_mul, norm_mul, Complex.norm_real]
  have h1 : (1 : ℝ) ≤ absNorm e := one_le_absNorm he
  have h2 : (1 : ℝ) ≤ √(absNorm (b * c) : ℝ) := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (one_le_absNorm hbc)
  have h3 : ‖D.M / (absNorm e : ℝ) / √(absNorm (b * c) : ℝ)‖ ≤ D.M := by
    rw [Real.norm_of_nonneg (by positivity)]
    calc D.M / (absNorm e : ℝ) / √(absNorm (b * c) : ℝ) ≤ D.M / 1 / 1 := by gcongr
      _ = D.M := by simp
  have h4 : ‖eisensteinQuadraticCharacter (b * c) e‖ ≤ 1 := norm_familyEntry_le _ _
  have h5 : ‖eisensteinQuadraticCharacter (b * c) (a₁ * a₂)‖ ≤ 1 := norm_familyEntry_le _ _
  have h6 := norm_mu_le e
  calc ‖mu e‖ * (‖eisensteinQuadraticCharacter (b * c) e‖ *
        (‖D.M / (absNorm e : ℝ) / √(absNorm (b * c) : ℝ)‖ *
          ‖eisensteinQuadraticCharacter (b * c) (a₁ * a₂)‖))
      ≤ 1 * (1 * (D.M * 1)) := by gcongr
    _ = D.M := by ring

theorem exists_norm_term_le (W : 𝓢(ℝ, ℂ)) {H : ℝ} (hH : 0 < H) :
    ∃ C ≥ (0 : ℝ), ∀ (M N K δ : ℝ) (g b c : Ideal 𝓔), 0 < M → 1 ≤ 2 * M * N → 0 < δ →
      1 ≤ N / absNorm g → SupportedPair N g b c →
      ∀ e ∈ idealDivisors (sixRad * g), ∀ a₁ ∈ idealDivisors sixRad,
        ∀ a₂ ∈ sieveIdeals (span {72}) K,
          ‖(block W M N K δ g (rowIndex a₂)).dualCoeff b c e a₁ a₂ *
            (coprimeSum (dualWeight W) (b * c)
              ((block W M N K δ g (rowIndex a₂)).dualV b c e a₁ a₂) -
            cutExpansion (dualWeight W) (b * c)
              ((block W M N K δ g (rowIndex a₂)).dualV b c e a₁ a₂)
              ((block W M N K δ g (rowIndex a₂)).dualV₀ e /
                (5 * (block W M N K δ g (rowIndex a₂)).S))
              (2 * (block W M N K δ g (rowIndex a₂)).dualV₀ e *
                (block W M N K δ g (rowIndex a₂)).S)
              (block W M N K δ g (rowIndex a₂)).L)‖ ≤
            M * (C * (idealDivisors (b * c)).card * ((2 * M * N) ^ δ) ^ (-H)) := by
  obtain ⟨C, hC0, hC⟩ := exists_coprimeSum_sub_cutExpansion_le (dualWeight W) hH
  refine ⟨C, hC0, fun M N K δ g b c hM hR hδ hP hsup e he a₁ ha₁ a₂ ha₂ => ?_⟩
  set D := block W M N K δ g (rowIndex a₂) with hD
  have hsg0 : sixRad * g ≠ ⊥ := mul_ne_zero sixRad_ne_bot hsup.starred.1.1
  have he0 := ne_bot_of_mem_idealDivisors hsg0 he
  have ha₁0 := ne_bot_of_mem_idealDivisors sixRad_ne_bot ha₁
  have hbc0 : b * c ≠ ⊥ := mul_ne_zero hsup.pair.left.1.1 hsup.pair.right.1.1
  have hrow : a₂ ∈ D.rows := Finset.mem_filter.mpr ⟨ha₂, rfl⟩
  obtain ⟨ha₂s, hB, hB2, -⟩ := D.mem_rows hrow
  have ha₂0 := ha₂s.1.1
  have hS : 1 ≤ D.S := Real.one_le_rpow hR hδ.le
  have hP0 : 0 < N / (absNorm g : ℝ) := by linarith
  obtain ⟨hF1, hF2⟩ := hsup.norm_prod_bounds hP
  have hNa1 : (1 : ℝ) ≤ absNorm a₁ := one_le_absNorm ha₁0
  have hNa12 : (absNorm a₁ : ℝ) ≤ 12 := by
    have := absNorm_le_real_of_dvd sixRad_ne_bot ((mem_idealDivisors sixRad_ne_bot).mp ha₁)
    rw [absNorm_sixRad] at this
    exact_mod_cast this
  have hB1 : (1 : ℝ) ≤ D.B := one_le_pow₀ (by norm_num)
  have hmul : (absNorm (a₁ * a₂) : ℝ) = absNorm a₁ * absNorm a₂ := by
    rw [map_mul, Nat.cast_mul]
  have hNa : D.B ≤ (absNorm (a₁ * a₂) : ℝ) := by
    rw [hmul]
    exact hB.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hNa1)
  have hNa' : (absNorm (a₁ * a₂) : ℝ) ≤ 24 * D.B := by
    rw [hmul]
    have h := mul_le_mul hNa12 hB2 (Nat.cast_nonneg _) (by norm_num)
    have : (2 : ℝ) * 2 ^ D.i = 2 * D.B := rfl
    linarith
  have hV : D.dualV b c e a₁ a₂ = √((absNorm e : ℝ) * absNorm (b * c) / M /
      absNorm (a₁ * a₂)) := by
    unfold BlockData.dualV
    congr 1
    simp only [map_mul, Nat.cast_mul, hD, block]
    ring
  have hV₀ : D.dualV₀ e = N / absNorm g * √(absNorm e : ℝ) / √(D.B * M) := rfl
  obtain ⟨h1, h2, h3, h4, h5⟩ := dual_params hP0 hF1 hF2 hB1 hNa hNa' (one_le_absNorm he0)
    hM hS hV hV₀
  have hsq : Squarefree (b * c) := hsup.pair.starred.2
  have hmain := hC (b * c) hsq (D.dualV b c e a₁ a₂) D.S (D.dualV₀ e / (5 * D.S))
    (2 * D.dualV₀ e * D.S) D.L h1 hS h2 h3 h4 (by simpa [BlockData.L] using h5)
  rw [norm_mul]
  exact mul_le_mul (norm_dualCoeff_le D a₁ a₂ hM he0 hbc0) hmain (norm_nonneg _) hM.le

lemma rpow_rpow_neg_div {R δ : ℝ} (hR : 0 < R) (hδ : 0 < δ) :
    (R ^ δ) ^ (-(8 / δ)) = (R ^ 8)⁻¹ := by
  rw [← Real.rpow_mul hR.le]
  have : δ * -(8 / δ) = -((8 : ℕ) : ℝ) := by push_cast; field_simp
  rw [this, Real.rpow_neg hR.le, Real.rpow_natCast]

theorem exists_norm_mainSum_le (W : 𝓢(ℝ, ℂ)) {δ ν : ℝ} (hδ : 0 < δ) (hν : 0 < ν) :
    ∃ C ≥ (0 : ℝ), ∀ M N K : ℝ, InWindow ν M N K → ∀ g b c : Ideal 𝓔, 1 ≤ N / absNorm g →
      SupportedPair N g b c →
      ‖∑ e ∈ idealDivisors (sixRad * g), ∑ a₁ ∈ idealDivisors sixRad,
        ∑ a₂ ∈ sieveIdeals (span {72}) K,
          (block W M N K δ g (rowIndex a₂)).dualCoeff b c e a₁ a₂ *
            (coprimeSum (dualWeight W) (b * c)
              ((block W M N K δ g (rowIndex a₂)).dualV b c e a₁ a₂) -
            cutExpansion (dualWeight W) (b * c)
              ((block W M N K δ g (rowIndex a₂)).dualV b c e a₁ a₂)
              ((block W M N K δ g (rowIndex a₂)).dualV₀ e /
                (5 * (block W M N K δ g (rowIndex a₂)).S))
              (2 * (block W M N K δ g (rowIndex a₂)).dualV₀ e *
                (block W M N K δ g (rowIndex a₂)).S)
              (block W M N K δ g (rowIndex a₂)).L)‖ ≤ C / (2 * M * N) := by
  obtain ⟨K₀, hK₀⟩ := exists_card_idealsLe_le
  set k₀ := max K₀ 0 with hk₀
  have hk₀0 : 0 ≤ k₀ := le_max_right _ _
  have hK₀' : ∀ x : ℝ, 1 ≤ x → ((idealsLe x).card : ℝ) ≤ k₀ * x := fun x hx =>
    (hK₀ x hx).trans (by gcongr; exact le_max_left _ _)
  have hH : 0 < 8 / δ := by positivity
  obtain ⟨Cτ, hCτ0, hCτ⟩ := exists_norm_term_le W hH
  refine ⟨576 * k₀ ^ 4 * Cτ, by positivity, fun M N K hwin g b c hP hsup => ?_⟩
  obtain ⟨hM, hN, hK, hlow, hup⟩ := hwin
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hx : 1 ≤ M * N := by nlinarith
  have hR : 1 ≤ 2 * M * N := by nlinarith
  have hR0 : 0 < 2 * M * N := by linarith
  have hKM : K ≤ M := by
    refine hup.trans ?_
    have : (M * N) ^ (-ν) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx (by linarith)
    nlinarith
  obtain ⟨hg1, hgN, hPN, hgF⟩ := hsup.norm_facts hP
  have hbc0 : b * c ≠ ⊥ := mul_ne_zero hsup.pair.left.1.1 hsup.pair.right.1.1
  have hF := (hsup.norm_prod_bounds hP).2
  have hsg0 : sixRad * g ≠ ⊥ := mul_ne_zero sixRad_ne_bot hsup.starred.1.1
  have hSH : ((2 * M * N) ^ δ) ^ (-(8 / δ)) = ((2 * M * N) ^ 8)⁻¹ :=
    rpow_rpow_neg_div hR0 hδ
  -- the counts
  have hce : ((idealDivisors (sixRad * g)).card : ℝ) ≤ 12 * k₀ * N := by
    refine (card_idealDivisors_le_of hK₀' hsg0).trans ?_
    rw [map_mul, absNorm_sixRad]
    push_cast
    calc k₀ * (12 * (absNorm g : ℝ)) ≤ k₀ * (12 * N) := by gcongr
      _ = 12 * k₀ * N := by ring
  have hca : ((idealDivisors sixRad).card : ℝ) ≤ 12 * k₀ := by
    refine (card_idealDivisors_le_of hK₀' sixRad_ne_bot).trans ?_
    rw [absNorm_sixRad]; push_cast; linarith
  have hcr : ((sieveIdeals (span {(72 : 𝓔)}) K).card : ℝ) ≤ k₀ * K := by
    refine le_trans ?_ (hK₀' K hK)
    exact_mod_cast Finset.card_le_card
      (sieveIdeals_subset_idealsLe : sieveIdeals (span {(72 : 𝓔)}) K ⊆ idealsLe K)
  have hct : ((idealDivisors (b * c)).card : ℝ) ≤ k₀ * (4 * N ^ 2) := by
    refine (card_idealDivisors_le_of hK₀' hbc0).trans ?_
    have : (absNorm (b * c) : ℝ) ≤ 4 * N ^ 2 := by
      refine hF.trans ?_
      have : (N / absNorm g) ^ 2 ≤ N ^ 2 := pow_le_pow_left₀ (by linarith) hPN 2
      linarith
    gcongr
  -- the sum
  have hterm := fun e he a₁ ha₁ a₂ ha₂ =>
    hCτ M N K δ g b c hM0 hR hδ hP hsup e he a₁ ha₁ a₂ ha₂
  rw [hSH] at hterm
  have hτ0 : (0 : ℝ) ≤ (idealDivisors (b * c)).card := Nat.cast_nonneg _
  have hR8 : 0 < (2 * M * N) ^ 8 := by positivity
  have key : N ^ 3 * K * M ≤ (2 * M * N) ^ 7 := by
    have h1 : N ≤ 2 * M * N := by nlinarith
    have h2 : M ≤ 2 * M * N := by nlinarith
    have h3 : N ^ 3 * K * M ≤ (2 * M * N) ^ 3 * (2 * M * N) * (2 * M * N) := by
      gcongr
      exact hKM.trans h2
    calc N ^ 3 * K * M ≤ (2 * M * N) ^ 3 * (2 * M * N) * (2 * M * N) := h3
      _ = (2 * M * N) ^ 5 := by ring
      _ ≤ (2 * M * N) ^ 7 := pow_le_pow_right₀ hR (by norm_num)
  refine (norm_sum_le _ _).trans ?_
  calc ∑ e ∈ idealDivisors (sixRad * g), ‖∑ a₁ ∈ idealDivisors sixRad,
        ∑ a₂ ∈ sieveIdeals (span {72}) K,
          (block W M N K δ g (rowIndex a₂)).dualCoeff b c e a₁ a₂ *
            (coprimeSum (dualWeight W) (b * c)
              ((block W M N K δ g (rowIndex a₂)).dualV b c e a₁ a₂) -
            cutExpansion (dualWeight W) (b * c)
              ((block W M N K δ g (rowIndex a₂)).dualV b c e a₁ a₂)
              ((block W M N K δ g (rowIndex a₂)).dualV₀ e /
                (5 * (block W M N K δ g (rowIndex a₂)).S))
              (2 * (block W M N K δ g (rowIndex a₂)).dualV₀ e *
                (block W M N K δ g (rowIndex a₂)).S)
              (block W M N K δ g (rowIndex a₂)).L)‖
      ≤ ∑ e ∈ idealDivisors (sixRad * g), ∑ a₁ ∈ idealDivisors sixRad,
          ∑ a₂ ∈ sieveIdeals (span {72}) K,
            M * (Cτ * (idealDivisors (b * c)).card * ((2 * M * N) ^ 8)⁻¹) :=
        Finset.sum_le_sum fun e he => (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₁ ha₁ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a₂ ha₂ => hterm e he a₁ ha₁ a₂ ha₂))
    _ = (idealDivisors (sixRad * g)).card * ((idealDivisors sixRad).card *
          ((sieveIdeals (span {72}) K).card *
            (M * (Cτ * (idealDivisors (b * c)).card * ((2 * M * N) ^ 8)⁻¹)))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
        rfl
    _ ≤ (12 * k₀ * N) * ((12 * k₀) * ((k₀ * K) *
          (M * (Cτ * (k₀ * (4 * N ^ 2)) * ((2 * M * N) ^ 8)⁻¹)))) := by
        have hX : M * (Cτ * ((idealDivisors (b * c)).card : ℝ) * ((2 * M * N) ^ 8)⁻¹) ≤
            M * (Cτ * (k₀ * (4 * N ^ 2)) * ((2 * M * N) ^ 8)⁻¹) := by
          have := mul_le_mul_of_nonneg_left hct hCτ0
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (by positivity))
            hM0.le
        have hX0 : 0 ≤ M * (Cτ * ((idealDivisors (b * c)).card : ℝ) * ((2 * M * N) ^ 8)⁻¹) := by
          positivity
        have h1 := mul_le_mul hcr hX hX0 (by positivity)
        have h2 := mul_le_mul hca h1 (by positivity) (by positivity)
        exact mul_le_mul hce h2 (by positivity) (by positivity)
    _ = 576 * k₀ ^ 4 * Cτ * (N ^ 3 * K * M) / (2 * M * N) ^ 8 := by field_simp; ring
    _ ≤ 576 * k₀ ^ 4 * Cτ * (2 * M * N) ^ 7 / (2 * M * N) ^ 8 := by
        gcongr
    _ = 576 * k₀ ^ 4 * Cτ / (2 * M * N) := by field_simp

end params

/-- Dual expansion of [§4, (9)](../../../docs/gl-sieve/report.md#eq-9). On this side the complete row sum is `Σ_B (T - E₁ - E₂ + E₃)` up to `O(R⁻¹)`. -/
theorem dualExpansion (quad : DeloupTuraevTheorem1) {W : 𝓢(ℝ, ℂ)} (hW : IsSieveWeight W) :
    DualExpansion W := by
  intro δ ν hδ hδ' hν
  obtain ⟨C₁, hC₁, h₁⟩ := exists_norm_mainSum_le W hδ hν
  obtain ⟨C₂, hC₂, h₂⟩ := exists_norm_tailSum_le W hν
  refine ⟨C₁ + C₂, by positivity, fun M N K hwin g b c hP hsup => ?_⟩
  have hM : 0 < M := by have := hwin.1; linarith
  rw [completeRowSum_sub_blocks quad hW hM hwin.2.2.1 hsup.starred hsup.pair (hsup.ne_top hP),
    add_div]
  exact (norm_add_le _ _).trans
    (add_le_add (h₁ M N K hwin g b c hP hsup) (h₂ M N K hwin g b c hP hsup))

end Masullo.QRH.MeanSquare
