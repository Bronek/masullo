import Masullo.QRH.MeanSquare.General.GcdExpansion

/-! # Uniform separation of the first dual tail in the cutoff window [(10)](../../../../docs/gl-sieve/report.md#eq-10 "Report, §4") -/

noncomputable section
open Classical NumberField Ideal Finset Filter

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)

theorem shellProduct_bounds {s : 𝓘} {P : ℝ} (hP : 0 ≤ P) {p : 𝓘 × 𝓘} (hp : p ∈ coprimePairs s P) :
    P^2 ≤ (absNorm (p.1*p.2) : ℝ) ∧ (absNorm (p.1*p.2) : ℝ) ≤ (2*P)^2 := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
  obtain ⟨la,ua,-⟩ := (mem_shell hP).mp ha
  obtain ⟨lb,ub,-⟩ := (mem_shell hP).mp hb
  simp only [map_mul,Nat.cast_mul,sq]
  exact ⟨mul_le_mul la.le lb.le hP (by positivity),mul_le_mul ua ub (by positivity) (by positivity)⟩

/-- Above a field-dependent threshold in [(10)](../../../../docs/gl-sieve/report.md#eq-10 "Report, §4"), K/X exceeds R^t uniformly for
every coprime column pair and every divisor of sg. Here 2t ≤ ν. -/
theorem dualTail_window (s : 𝓘) {ν t : ℝ} (ht : 0 < t) (htν : 2*t ≤ ν) :
    ∃ R₀ : ℝ, ∀ {M N K : ℝ}, 1 ≤ M → 1 ≤ N → R₀ ≤ 2*M*N → N^2/M*(M*N)^ν ≤ K →
      ∀ {g : 𝓘}, g ∈ shellDivisors s N → ∀ p ∈ coprimePairs s (N/absNorm g), ∀ e ∈ idealDivisors (s*g),
        let X := (absNorm e : ℝ)*absNorm (p.1*p.2)/M
        (2*M*N)^t*X ≤ K := by
  obtain ⟨R₀,h₀⟩ := tendsto_atTop_atTop.mp (tendsto_rpow_atTop ht) (4*(absNorm s : ℝ)*2^ν)
  refine ⟨R₀,?_⟩
  intro M N K hM hN hR₀ hK g hg p hp e he X
  let R := 2*M*N
  let G : ℝ := absNorm g
  have hg' := (shellDivisor_good (zero_le_one.trans hN) hg).1
  have hG : 1 ≤ G := by dsimp [G]; exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr hg'.ne_zero)
  have hG₀ := zero_lt_one.trans_le hG
  have hM₀ := zero_lt_one.trans_le hM
  have hN₀ := zero_lt_one.trans_le hN
  have hR : 1 ≤ R := by dsimp [R]; nlinarith [le_mul_of_one_le_right hM₀.le hN]
  have hE : (absNorm e : ℝ) ≤ absNorm s*G := by
    have h := (mem_idealsLe (Nat.cast_nonneg _)).mp (mem_filter.mp he).1
    simpa only [G,map_mul,Nat.cast_mul] using h
  have hF := (shellProduct_bounds (div_nonneg hN₀.le hG₀.le) hp).2
  have hX : X ≤ (4*absNorm s)*(N^2/M) := by
    change (absNorm e : ℝ)*absNorm (p.1*p.2)/M ≤ _
    calc _ ≤ (absNorm s*G)*(2*(N/G))^2/M := by gcongr
         _ = (4*absNorm s)*(N^2/M)/G := by field_simp; ring
         _ ≤ _ := div_le_self (by positivity) hG
  have hrpos := zero_lt_one.trans_le hR
  have hQ : R^t*(4*absNorm s) ≤ (M*N)^ν := by
    have eq : (M*N)^ν = R^ν/2^ν := by
      dsimp [R]; rw [mul_assoc (2:ℝ),Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (mul_nonneg hM₀.le hN₀.le)]; field_simp
    rw [eq,le_div_iff₀ (by positivity)]
    calc _ = R^t*(4*(absNorm s : ℝ)*2^ν) := by ring
         _ ≤ R^t*R^t := by gcongr; exact h₀ _ hR₀
         _ = R^(2*t) := by rw [two_mul, Real.rpow_add hrpos]
         _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR htν
  calc R^t*X ≤ R^t*((4*absNorm s)*(N^2/M)) := mul_le_mul_of_nonneg_left hX (Real.rpow_nonneg hrpos.le _)
       _ ≤ (M*N)^ν*(N^2/M) := by rw [← mul_assoc]; gcongr
       _ ≤ _ := (mul_comm ..).le.trans hK

/-- A single truncation order makes both the square and the first dual
denominators dominate R^q. -/
theorem exists_tailOrder {t : ℝ} (ht : 0 < t) (q : ℕ) :
    ∃ n : ℕ, ∀ {R Y : ℝ}, 1 ≤ R → R^t ≤ Y → R^q ≤ Y^(n+1) := by
  obtain ⟨n,hn⟩ := exists_nat_ge ((q:ℝ)/t)
  refine ⟨n,?_⟩
  intro R Y hR hY
  have h := (div_le_iff₀ ht).mp hn
  calc R^q = R^(q:ℝ) := (Real.rpow_natCast ..).symm
       _ ≤ R^(t*(n+1:ℕ)) := Real.rpow_le_rpow_of_exponent_le hR (by push_cast; nlinarith)
       _ = (R^t)^(n+1) := by rw [Real.rpow_mul (zero_le_one.trans hR),Real.rpow_natCast]
       _ ≤ _ := pow_le_pow_left₀ (Real.rpow_nonneg (zero_le_one.trans hR) _) hY _

end Masullo.QRH.MeanSquare.General
