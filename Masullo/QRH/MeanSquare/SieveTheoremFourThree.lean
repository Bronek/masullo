import Masullo.QRH.MeanSquare.SieveGcd
import Masullo.QRH.MeanSquare.SieveWeight
import Masullo.QRH.MeanSquare.Divisors

/-!
# Theorem 4.3 from the local fixed-gcd estimate

Summing the fixed-gcd estimate [§5, (15)](../../../docs/gl-sieve/report.md#eq-15) gives [§5, (16)](../../../docs/gl-sieve/report.md#eq-16)
(`TheoremFourThreeStep`). Fix `α ∈ (1, 2]`, `ε > 0`, `M, N ≥ 1`, and put `R = MN`, `ν = ε/4`.

* If `M < N R^ν`, then `(E_α)` suffices, since `N^α = N^(2α-1) M^(1-α) (M/N)^(α-1)`.
* Otherwise put `K = N² R^ν / M`, which lies in [GL’s cut-off window at (10)](../../../docs/gl-sieve/report.md#eq-10). Majorise the rows of the shell
  by the weighted rows of norm at most `3M` with `s(a) > K`, split the columns into classes,
  open the square in each class and group the pairs of columns by their gcd. The fixed-gcd estimate
  bounds each group, and the [gcd sum following (15)](../../../docs/gl-sieve/report.md#eq-15), `Σ_g Σ_u Z_{g,u}² ≪ N^ν ‖z‖²`, sums them.
-/

noncomputable section

open NumberField Ideal Finset
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

/-- The gcds that occur. -/
def gcdSet (N : ℝ) : Finset (Ideal 𝓔) := (sieveShell N ×ˢ sieveShell N).image fun p => p.1 ⊔ p.2

open Classical in
/-- The columns of the shell of class `u`. -/
def classCols (N : ℝ) (u : QuadraticFamilyClass) : Finset (Ideal 𝓔) :=
  (sieveShell N).filter (familyClass · = u)

lemma ofReal_norm_sq_sum {ι : Type*} (s : Finset ι) (z h : ι → ℂ)
    (hh : ∀ b, conj (h b) = h b) :
    ((‖∑ b ∈ s, z b * h b‖ ^ 2 : ℝ) : ℂ) =
      ∑ p ∈ s ×ˢ s, z p.1 * conj (z p.2) * (h p.1 * h p.2) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [map_mul, hh]
  ring

/-- Opening the square in one class and grouping by the exact gcd (GL 521–525). -/
theorem weighted_rows_eq_sum_localSum (W : 𝓢(ℝ, ℂ)) (hW : ∀ x, (W x).im = 0)
    (M N K : ℝ) (u : QuadraticFamilyClass) (z : Ideal 𝓔 → ℂ) :
    ((∑ a ∈ gcdRows M K, (W (absNorm a / M)).re *
        ‖∑ b ∈ classCols N u, z b * familyEntry a b‖ ^ 2 : ℝ) : ℂ) =
      ∑ g ∈ gcdSet N, localSum W M N K g u z := by
  classical
  have hre (x : ℝ) : ((W x).re : ℂ) = W x := Complex.ext rfl (by simp [hW x])
  have hmaps : ∀ p ∈ classCols N u ×ˢ classCols N u, p.1 ⊔ p.2 ∈ gcdSet N := fun p hp =>
    Finset.mem_image_of_mem _ (Finset.product_subset_product (Finset.filter_subset _ _)
      (Finset.filter_subset _ _) hp)
  have hpairs (g : Ideal 𝓔) : gcdPairs N g u =
      (classCols N u ×ˢ classCols N u).filter fun p => p.1 ⊔ p.2 = g := by
    ext p
    simp only [gcdPairs, classCols, Finset.mem_filter, Finset.mem_product]
    tauto
  rw [Complex.ofReal_sum]
  simp_rw [Complex.ofReal_mul, hre, ofReal_norm_sq_sum _ _ _ (conj_familyEntry _),
    Finset.mul_sum]
  rw [Finset.sum_comm, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [localSum, hpairs]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem sieveShell_subset_gcdRows {M K : ℝ} (hM : 0 ≤ M) (hK : K ≤ M) :
    sieveShell M ⊆ gcdRows M K := by
  classical
  intro a ha
  simp only [sieveShell, Finset.mem_filter, mem_sieveIdeals (by linarith : (0 : ℝ) ≤ 2 * M)]
    at ha
  obtain ⟨⟨hle, hsq, hcop⟩, hlt⟩ := ha
  have h6 : AwayFromSix a := ⟨hsq.ne_zero, hcop.of_isCoprime_of_dvd_right
    (span_singleton_dvd_span_singleton_iff_dvd.mpr ⟨12, by norm_num⟩)⟩
  simp only [gcdRows, Finset.mem_filter, mem_idealsLe (by linarith : (0 : ℝ) ≤ 3 * M)]
  refine ⟨by linarith, h6, ?_⟩
  rw [sqfreeNorm_of_starred ⟨h6, hsq⟩]
  linarith

/-- Cauchy–Schwarz over the classes. -/
theorem norm_sq_le_card_mul_sum_classes (N : ℝ) (z : Ideal 𝓔 → ℂ) (a : Ideal 𝓔) :
    ‖∑ b ∈ sieveShell N, z b * familyEntry a b‖ ^ 2 ≤
      Fintype.card QuadraticFamilyClass *
        ∑ u : QuadraticFamilyClass, ‖∑ b ∈ classCols N u, z b * familyEntry a b‖ ^ 2 := by
  classical
  have hsplit : ∑ b ∈ sieveShell N, z b * familyEntry a b =
      ∑ u : QuadraticFamilyClass, ∑ b ∈ classCols N u, z b * familyEntry a b := by
    rw [← Finset.sum_fiberwise (sieveShell N) familyClass]
    rfl
  rw [hsplit]
  calc _ ≤ (∑ u : QuadraticFamilyClass, ‖∑ b ∈ classCols N u, z b * familyEntry a b‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
        simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ)
          (f := fun u : QuadraticFamilyClass => ‖∑ b ∈ classCols N u, z b * familyEntry a b‖)

/-- In the [gcd sum following (15)](../../../docs/gl-sieve/report.md#eq-15), each `b` has at most `τ(b) ≪ N^η` gcds `g ∣ b`. -/
theorem sum_localNormSq_le {η : ℝ} (hη : 0 < η) : ∃ C ≥ (0 : ℝ), ∀ N : ℝ, 1 ≤ N →
    ∀ z : Ideal 𝓔 → ℂ, ∑ g ∈ gcdSet N, ∑ u : QuadraticFamilyClass, localNormSq N g u z ≤
      C * N ^ η * ∑ b ∈ sieveShell N, ‖z b‖ ^ 2 := by
  classical
  obtain ⟨C, hC, hτ⟩ := card_idealDivisors_le hη
  refine ⟨C * 2 ^ η, by positivity, fun N hN z => ?_⟩
  have hN0 : 0 ≤ N := by linarith
  have hclass (g : Ideal 𝓔) : ∑ u : QuadraticFamilyClass, localNormSq N g u z =
      ∑ b ∈ sieveShell N, if g ∣ b then ‖z b‖ ^ 2 else 0 := by
    rw [← Finset.sum_filter, ← Finset.sum_fiberwise ((sieveShell N).filter (g ∣ ·)) familyClass]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [localNormSq, Finset.filter_filter]
  simp_rw [hclass]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  simp only [sieveShell, Finset.mem_filter, mem_sieveIdeals (by linarith : (0 : ℝ) ≤ 2 * N)]
    at hb
  have hb0 : b ≠ ⊥ := hb.1.2.1.ne_zero
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard : (((gcdSet N).filter (· ∣ b)).card : ℝ) ≤ C * 2 ^ η * N ^ η := by
    calc _ ≤ ((idealDivisors b).card : ℝ) := by
          refine Nat.cast_le.mpr (Finset.card_le_card fun g hg => ?_)
          exact (mem_idealDivisors hb0).mpr (Finset.mem_filter.mp hg).2
      _ ≤ C * (absNorm b : ℝ) ^ η := hτ b hb0
      _ ≤ C * (2 * N) ^ η := by gcongr; exact hb.1.1
      _ = _ := by rw [Real.mul_rpow (by norm_num) hN0]; ring
  exact mul_le_mul_of_nonneg_right hcard (sq_nonneg _)

lemma div_absNorm_le {N : ℝ} (hN : 0 ≤ N) (g : Ideal 𝓔) : N / absNorm g ≤ N := by
  rcases Nat.eq_zero_or_pos (absNorm g) with h | h
  · simp [h, hN]
  · exact div_le_self hN (by exact_mod_cast h)

lemma localNormSq_nonneg (N : ℝ) (g : Ideal 𝓔) (u : QuadraticFamilyClass) (z : Ideal 𝓔 → ℂ) :
    0 ≤ localNormSq N g u z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem theoremFourThreeStep_of_local
    (h : ∀ α : ℝ, 1 < α → α ≤ 2 → ShellExponent α → ∃ W, IsSieveWeight W ∧ LocalGcdEstimate α W) :
    TheoremFourThreeStep := by
  classical
  intro α hα1 hα2 hE ε hε
  obtain ⟨W, hW, hloc⟩ := h α hα1 hα2 hE
  set ν := ε / 4 with hν
  have hν0 : 0 < ν := by positivity
  obtain ⟨C₁, hC₁, hb₁⟩ := hE ν hν0
  obtain ⟨C₂, hC₂, hb₂⟩ := hloc ν ν hν0 hν0
  obtain ⟨C₃, hC₃, hb₃⟩ := sum_localNormSq_le hν0
  set q : ℝ := (Fintype.card QuadraticFamilyClass : ℝ) with hq
  have hq0 : 0 ≤ q := Nat.cast_nonneg _
  refine ⟨C₁ + 2 * 2 ^ ν * q * C₂ * C₃, by positivity, fun M N hM hN => ?_⟩
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hR1 : 1 ≤ M * N := one_le_mul_of_one_le_of_one_le hM hN
  have hR0 : 0 < M * N := by positivity
  have hRpow {a b : ℝ} (hab : a ≤ b) : (M * N) ^ a ≤ (M * N) ^ b :=
    Real.rpow_le_rpow_of_exponent_le hR1 hab
  have hRν1 : 1 ≤ (M * N) ^ ν := Real.one_le_rpow hR1 hν0.le
  have hR2ν1 : 1 ≤ (M * N) ^ (2 * ν) := Real.one_le_rpow hR1 (by linarith)
  set T := N ^ (2 * α - 1) * M ^ (1 - α) with hT
  have hT0 : 0 ≤ T := by positivity
  have hS : 0 ≤ M + N + T := by positivity
  by_cases hcase : M < N * (M * N) ^ ν
  · -- `(E_α)` directly.
    have hid : N ^ α = T * (M / N) ^ (α - 1) := by
      have hNp : 0 < N ^ (α - 1) := by positivity
      have e1 : M ^ (1 - α) * M ^ (α - 1) = 1 := by
        rw [← Real.rpow_add hM0]; simp
      have e2 : N ^ (2 * α - 1) = N ^ α * N ^ (α - 1) := by
        rw [← Real.rpow_add hN0]; ring_nf
      rw [Real.div_rpow hM0.le hN0.le, hT, e2]
      calc N ^ α = N ^ α * (M ^ (1 - α) * M ^ (α - 1)) * (N ^ (α - 1) / N ^ (α - 1)) := by
            rw [e1, div_self hNp.ne']; ring
        _ = _ := by ring
    have hNα : N ^ α ≤ T * (M * N) ^ ν := by
      rw [hid]
      gcongr
      calc (M / N) ^ (α - 1) ≤ ((M * N) ^ ν) ^ (α - 1) :=
            Real.rpow_le_rpow (by positivity)
              ((div_le_iff₀ hN0).mpr (by linarith [mul_comm ((M * N) ^ ν) N])) (by linarith)
        _ = (M * N) ^ (ν * (α - 1)) := (Real.rpow_mul hR0.le _ _).symm
        _ ≤ (M * N) ^ ν := hRpow (by nlinarith)
    refine (hb₁ M N hM hN).mono ?_
    calc C₁ * (M * N) ^ ν * (M + N ^ α)
        ≤ C₁ * (M * N) ^ ν * ((M * N) ^ ν * (M + N + T)) := by
          gcongr
          nlinarith [mul_le_mul_of_nonneg_right hRν1 (by linarith : 0 ≤ M + N)]
      _ = C₁ * (M * N) ^ (2 * ν) * (M + N + T) := by
          rw [two_mul, Real.rpow_add hR0]; ring
      _ ≤ (C₁ + 2 * 2 ^ ν * q * C₂ * C₃) * (M * N) ^ ε * (M + N + T) := by
          gcongr
          · exact le_add_of_nonneg_right (by positivity)
          · linarith
  · -- The local estimate at `K = N² R^ν / M`.
    push Not at hcase
    set K := N ^ 2 * (M * N) ^ ν / M with hK
    have hK0 : 0 < K := by positivity
    have hKlo : N ^ 2 / M * (M * N) ^ ν ≤ K := le_of_eq (by rw [hK]; ring)
    have hKhi : K ≤ M * (M * N) ^ (-ν) := by
      rw [Real.rpow_neg hR0.le, ← div_eq_mul_inv, hK,
        div_le_div_iff₀ hM0 (by positivity)]
      have h0 : 0 ≤ N * (M * N) ^ ν := by positivity
      nlinarith [mul_self_le_mul_self h0 hcase]
    have hKM : K ≤ M := hKhi.trans (mul_le_of_le_one_right hM0.le
      (Real.rpow_le_one_of_one_le_of_nonpos hR1 (by linarith)))
    set E := M + N + √M * K ^ (α - 1 / 2) + N * √(M / K) with hE
    have h1 : √M * K ^ (α - 1 / 2) = T * (M * N) ^ (ν * (α - 1 / 2)) := by
      have eM : M ^ (1 / 2 : ℝ) / M ^ (α - 1 / 2) = M ^ (1 - α) := by
        rw [← Real.rpow_sub hM0]; congr 1; ring
      have eN : (N ^ 2) ^ (α - 1 / 2) = N ^ (2 * α - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; congr 1; push_cast; ring
      rw [Real.sqrt_eq_rpow, hK, Real.div_rpow (by positivity) hM0.le,
        Real.mul_rpow (by positivity) (by positivity), eN, ← Real.rpow_mul hR0.le, hT, ← eM]
      ring
    have h2 : N * √(M / K) ≤ M := by
      have hsq : N ^ 2 * (M / K) = M ^ 2 / (M * N) ^ ν := by
        rw [hK]; field_simp
      rw [← Real.sqrt_sq hN0.le, ← Real.sqrt_mul (sq_nonneg _), hsq]
      calc √(M ^ 2 / (M * N) ^ ν) ≤ √(M ^ 2) :=
            Real.sqrt_le_sqrt (div_le_self (sq_nonneg _) hRν1)
        _ = M := Real.sqrt_sq hM0.le
    have hEle : E ≤ 2 * (M * N) ^ (2 * ν) * (M + N + T) := by
      have h3 : T * (M * N) ^ (ν * (α - 1 / 2)) ≤ T * (M * N) ^ (2 * ν) :=
        mul_le_mul_of_nonneg_left (hRpow (by nlinarith)) hT0
      rw [hE, h1]
      nlinarith [mul_le_mul_of_nonneg_right hR2ν1 (by linarith : 0 ≤ M + N)]
    intro z
    have hloc' (g : Ideal 𝓔) (u : QuadraticFamilyClass) :
        ‖localSum W M N K g u z‖ ≤ C₂ * (2 * M * N) ^ ν * localNormSq N g u z * E := by
      refine (hb₂ M N K hM hN hK0 hKlo hKhi g u z).trans
        (mul_le_mul_of_nonneg_left ?_ (by have := localNormSq_nonneg N g u z; positivity))
      have hd := div_absNorm_le hN0.le g
      rw [hE]
      gcongr
    have hE0 : 0 ≤ E := by rw [hE]; positivity
    have hX : (2 * M * N) ^ ν = 2 ^ ν * (M * N) ^ ν := by
      rw [mul_assoc, Real.mul_rpow (by norm_num) hR0.le]
    have hNν : N ^ ν ≤ (M * N) ^ ν := Real.rpow_le_rpow hN0.le (by nlinarith) hν0.le
    have hexp : (M * N) ^ ν * (M * N) ^ ν * (M * N) ^ (2 * ν) = (M * N) ^ ε := by
      rw [← Real.rpow_add hR0, ← Real.rpow_add hR0]; congr 1; linarith
    have hW1 : ∀ a ∈ sieveShell M, 1 ≤ (W (absNorm a / M)).re := by
      intro a ha
      simp only [sieveShell, Finset.mem_filter, mem_sieveIdeals (by linarith : (0 : ℝ) ≤ 2 * M)]
        at ha
      exact hW.2.2.1 _ ((one_le_div hM0).mpr ha.2.le) ((div_le_iff₀ hM0).mpr (by linarith [ha.1.1]))
    set S := ∑ b ∈ sieveShell N, ‖z b‖ ^ 2 with hSdef
    have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc ∑ a ∈ sieveShell M, ‖∑ b ∈ sieveShell N, z b * familyEntry a b‖ ^ 2
        ≤ ∑ a ∈ sieveShell M, q * ∑ u : QuadraticFamilyClass,
            ‖∑ b ∈ classCols N u, z b * familyEntry a b‖ ^ 2 :=
          Finset.sum_le_sum fun a _ => norm_sq_le_card_mul_sum_classes N z a
      _ = q * ∑ u : QuadraticFamilyClass, ∑ a ∈ sieveShell M,
            ‖∑ b ∈ classCols N u, z b * familyEntry a b‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ q * ∑ u : QuadraticFamilyClass, ∑ a ∈ gcdRows M K, (W (absNorm a / M)).re *
            ‖∑ b ∈ classCols N u, z b * familyEntry a b‖ ^ 2 := by
          gcongr with u
          calc _ ≤ ∑ a ∈ sieveShell M, (W (absNorm a / M)).re *
                ‖∑ b ∈ classCols N u, z b * familyEntry a b‖ ^ 2 :=
                Finset.sum_le_sum fun a ha => le_mul_of_one_le_left (sq_nonneg _) (hW1 a ha)
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (sieveShell_subset_gcdRows hM0.le hKM)
                fun a _ _ => mul_nonneg (hW.2.1 _) (sq_nonneg _)
      _ ≤ q * ∑ u : QuadraticFamilyClass, ∑ g ∈ gcdSet N, ‖localSum W M N K g u z‖ := by
          gcongr with u
          refine (le_abs_self _).trans ?_
          rw [← Real.norm_eq_abs, ← Complex.norm_real, weighted_rows_eq_sum_localSum W hW.1]
          exact norm_sum_le _ _
      _ ≤ q * ∑ u : QuadraticFamilyClass, ∑ g ∈ gcdSet N,
            C₂ * (2 * M * N) ^ ν * localNormSq N g u z * E := by
          gcongr with u _ g _
          exact hloc' g u
      _ = q * (C₂ * (2 * M * N) ^ ν * E *
            ∑ g ∈ gcdSet N, ∑ u : QuadraticFamilyClass, localNormSq N g u z) := by
          congr 1
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun u _ => by ring
      _ ≤ q * (C₂ * (2 * M * N) ^ ν * E * (C₃ * N ^ ν * S)) := by
          gcongr
          exact hb₃ N hN z
      _ ≤ q * (C₂ * (2 ^ ν * (M * N) ^ ν) * (2 * (M * N) ^ (2 * ν) * (M + N + T)) *
            (C₃ * (M * N) ^ ν * S)) := by
          rw [hX]; gcongr
      _ = 2 * 2 ^ ν * q * C₂ * C₃ * ((M * N) ^ ν * (M * N) ^ ν * (M * N) ^ (2 * ν)) *
            (M + N + T) * S := by ring
      _ ≤ (C₁ + 2 * 2 ^ ν * q * C₂ * C₃) * (M * N) ^ ε * (M + N + T) * S := by
          rw [hexp]
          gcongr
          exact le_add_of_nonneg_left hC₁

end Masullo.QRH.MeanSquare
