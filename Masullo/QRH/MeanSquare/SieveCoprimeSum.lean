import Masullo.QRH.MeanSquare.SieveErrors

/-!
# Coprime ideal sums with cutoffs

`gl-note/repair/lemma72-corrected.md`, §3: formula (9) (Möbius over `d ∣ m`) followed by (4) at
scale `V / N d`, with the transformed sum cut to `Y < N d ≤ Z` and `N j ≤ L`. The remainder is
`≪ S ^ (-H)` per divisor, for every `H`.
-/

noncomputable section

open NumberField Ideal Finset
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

open Classical in
/-- `Σ_{v ≠ 0, (v, m) = 1} f(N v / V)`. -/
def coprimeSum (f : 𝓢(ℝ, ℂ)) (m : Ideal 𝓔) (V : ℝ) : ℂ :=
  ∑' v : {v : Ideal 𝓔 // v ≠ ⊥}, if IsCoprime v.1 m then f (absNorm v.1 / V) else 0

/-- Möbius over `d ∣ m`, then (4) at scale `V / N d` for `N d ≤ Z`, keeping the transformed sum
only for `Y < N d ≤ Z` and `N j ≤ L`. -/
def cutExpansion (f : 𝓢(ℝ, ℂ)) (m : Ideal 𝓔) (V Y Z L : ℝ) : ℂ :=
  ∑ d ∈ idealDivisors m, mu d *
    ((((V / absNorm d : ℝ) : ℂ) * zeroMode f)
      - (if Z < (absNorm d : ℝ) then ((V / absNorm d : ℝ) : ℂ) * zeroMode f else 0)
      - (if (absNorm d : ℝ) ≤ Z then f 0 / Nat.card 𝓔ˣ else 0)
      + (if Y < (absNorm d : ℝ) ∧ (absNorm d : ℝ) ≤ Z then ((V / absNorm d : ℝ) : ℂ) *
          ∑ j ∈ BlockData.nonzeroUpTo L, sqTransform f (V / absNorm d * absNorm j) else 0))

/-! ### Decay and counting -/

lemma exists_norm_le_div_pow (f : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x : ℝ, 0 < x → ‖f x‖ ≤ C / x ^ k := by
  obtain ⟨C, hC0, hC⟩ := f.decay k 0
  refine ⟨C, hC0.le, fun x hx => ?_⟩
  rw [le_div_iff₀ (by positivity)]
  have := hC x
  rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg hx.le] at this
  linarith

/-- The tail `Σ_{N v ≥ T} N v ^ (-(n+2)) ≪ T ^ (-(n+1))`, by dyadic shells. -/
lemma exists_sum_inv_pow_le (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ T : ℝ, 1 ≤ T → ∀ S : Finset {v : Ideal 𝓔 // v ≠ ⊥},
      (∀ v ∈ S, T ≤ (absNorm v.1 : ℝ)) →
      ∑ v ∈ S, 1 / (absNorm v.1 : ℝ) ^ (n + 2) ≤ K / T ^ (n + 1) := by
  classical
  obtain ⟨K, hK⟩ := exists_card_idealsLe_le
  have hK0 : 0 ≤ K := by
    have := hK 1 le_rfl
    have := (Nat.cast_nonneg (idealsLe 1 : Finset (Ideal 𝓔)).card : (0 : ℝ) ≤ _)
    linarith
  refine ⟨2 ^ (n + 3) * K, by positivity, fun T hT S hS => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt
    (∑ v ∈ S, (absNorm v.1 : ℝ) / T) (by norm_num : (1 : ℝ) < 2)
  set ρ : ℝ := (1 / 2) ^ (n + 2) with hρ
  set ind : ℕ → {v : Ideal 𝓔 // v ≠ ⊥} → ℝ :=
    fun m v => if (absNorm v.1 : ℝ) ≤ 2 ^ m * T then 1 else 0 with hind
  have hpt : ∀ v ∈ S, 1 / (absNorm v.1 : ℝ) ^ (n + 2) ≤
      2 ^ (n + 2) / T ^ (n + 2) * ∑ m ∈ Finset.range (M + 1), ρ ^ m * ind m v := by
    intro v hv
    set x : ℝ := ((absNorm v.1 : ℕ) : ℝ) with hx
    have hxT : T ≤ x := hS v hv
    have hx0 : 0 < x := by linarith
    have hxM : x ≤ 2 ^ M * T := by
      have : x / T ≤ 2 ^ M :=
        (Finset.single_le_sum (f := fun v : {v : Ideal 𝓔 // v ≠ ⊥} => (absNorm v.1 : ℝ) / T)
          (fun _ _ => by positivity) hv).trans hM.le
      rwa [div_le_iff₀ hT0] at this
    have hex : ∃ m : ℕ, x ≤ 2 ^ m * T := ⟨M, hxM⟩
    have hm0M : Nat.find hex ≤ M := Nat.find_min' hex hxM
    have hsm := Nat.find_spec hex
    have hterm : ρ ^ Nat.find hex ≤ ∑ m ∈ Finset.range (M + 1), ρ ^ m * ind m v := by
      have := Finset.single_le_sum (f := fun m => ρ ^ m * ind m v)
        (fun m _ => by simp only [hind]; split_ifs <;> positivity)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hm0M))
      have e : ind (Nat.find hex) v = 1 := by
        simp only [hind]; split_ifs with h
        · rfl
        · exact absurd hsm h
      rwa [e, mul_one] at this
    have hc : 0 ≤ 2 ^ (n + 2) / T ^ (n + 2) := by positivity
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hterm hc)
    by_cases h : Nat.find hex = 0
    · rw [h, pow_zero, mul_one]
      calc 1 / x ^ (n + 2) ≤ 1 / T ^ (n + 2) :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hT0.le hxT _)
        _ ≤ 2 ^ (n + 2) / T ^ (n + 2) := by
            gcongr; exact one_le_pow₀ (by norm_num)
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h
      have hlt : 2 ^ j * T < x := not_le.mp (Nat.find_min hex (by omega))
      calc 1 / x ^ (n + 2) ≤ 1 / (2 ^ j * T) ^ (n + 2) :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by positivity) hlt.le _)
        _ = 2 ^ (n + 2) / T ^ (n + 2) * ρ ^ (j + 1) := by
            have hq : (2 ^ j * T) ^ (n + 2) = (2 ^ (n + 2)) ^ j * T ^ (n + 2) := by
              rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j]
            have hq0 : (0 : ℝ) < 2 ^ (n + 2) := by positivity
            have hT1 : (0 : ℝ) < T ^ (n + 2) := by positivity
            rw [hq, hρ, one_div_pow]
            generalize (2 : ℝ) ^ (n + 2) = q at hq0 ⊢
            generalize T ^ (n + 2) = t at hT1 ⊢
            field_simp
            rw [one_div_pow]
            field_simp
            ring
        _ = 2 ^ (n + 2) / T ^ (n + 2) * ρ ^ Nat.find hex := by rw [hj]
  have hcount : ∀ m : ℕ, ∑ v ∈ S, ind m v ≤ K * (2 ^ m * T) := fun m => by
    simp only [hind]
    rw [Finset.sum_boole]
    have h1 : 1 ≤ 2 ^ m * T := by
      nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := m)]
    refine le_trans ?_ (hK _ h1)
    exact_mod_cast Finset.card_le_card_of_injOn (fun v : {v : Ideal 𝓔 // v ≠ ⊥} => v.1)
      (fun v hv => (mem_idealsLe (by positivity)).mpr (Finset.mem_filter.mp hv).2)
      Subtype.val_injective.injOn
  have hgeom : ∀ m : ℕ, ρ ^ m * (K * (2 ^ m * T)) ≤ K * T * (1 / 2) ^ m := fun m => by
    have h2 : 2 * ρ ≤ 1 / 2 := by
      have : ρ ≤ (1 / 2) ^ 2 := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      simp only [hρ]
      nlinarith [this]
    calc ρ ^ m * (K * (2 ^ m * T)) = K * T * (2 * ρ) ^ m := by rw [mul_pow]; ring
      _ ≤ K * T * (1 / 2) ^ m := by
          gcongr
  calc ∑ v ∈ S, 1 / (absNorm v.1 : ℝ) ^ (n + 2)
      ≤ ∑ v ∈ S, 2 ^ (n + 2) / T ^ (n + 2) * ∑ m ∈ Finset.range (M + 1), ρ ^ m * ind m v :=
        Finset.sum_le_sum hpt
    _ = 2 ^ (n + 2) / T ^ (n + 2) * ∑ m ∈ Finset.range (M + 1), ρ ^ m * ∑ v ∈ S, ind m v := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp_rw [Finset.mul_sum]
    _ ≤ 2 ^ (n + 2) / T ^ (n + 2) * ∑ m ∈ Finset.range (M + 1), ρ ^ m * (K * (2 ^ m * T)) := by
        gcongr with m
        exact hcount m
    _ ≤ 2 ^ (n + 2) / T ^ (n + 2) * ∑ m ∈ Finset.range (M + 1), K * T * (1 / 2) ^ m := by
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m _ => hgeom m) (by positivity)
    _ = 2 ^ (n + 2) / T ^ (n + 2) * (K * T * ∑ m ∈ Finset.range (M + 1), (1 / 2 : ℝ) ^ m) := by
        rw [← Finset.mul_sum]
    _ ≤ 2 ^ (n + 2) / T ^ (n + 2) * (K * T * 2) := by
        gcongr; exact sum_geometric_two_le _
    _ = 2 ^ (n + 3) * K / T ^ (n + 1) := by field_simp; ring

/-- Decay of the sum over a finite set of nonzero ideals. -/
lemma exists_sum_norm_comp_le (f : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ u : ℝ, 0 < u → ∀ S : Finset {v : Ideal 𝓔 // v ≠ ⊥},
      ∑ v ∈ S, ‖f (absNorm v.1 / u)‖ ≤ C * u ^ (n + 2) := by
  obtain ⟨C0, hC0, hdec⟩ := exists_norm_le_div_pow f (n + 2)
  obtain ⟨K, hK0, hK⟩ := exists_sum_inv_pow_le n
  refine ⟨C0 * K, by positivity, fun u hu S => ?_⟩
  have h1 := hK 1 le_rfl S fun v _ => one_le_absNorm v.2
  calc ∑ v ∈ S, ‖f (absNorm v.1 / u)‖
      ≤ ∑ v ∈ S, C0 * u ^ (n + 2) * (1 / (absNorm v.1 : ℝ) ^ (n + 2)) :=
        Finset.sum_le_sum fun v _ => by
          have hv : (0 : ℝ) < absNorm v.1 := lt_of_lt_of_le one_pos (one_le_absNorm v.2)
          refine (hdec _ (by positivity)).trans (le_of_eq ?_)
          rw [div_pow]
          field_simp
    _ = C0 * u ^ (n + 2) * ∑ v ∈ S, 1 / (absNorm v.1 : ℝ) ^ (n + 2) := by rw [Finset.mul_sum]
    _ ≤ C0 * u ^ (n + 2) * (K / 1 ^ (n + 1)) := by gcongr
    _ = C0 * K * u ^ (n + 2) := by rw [one_pow, div_one]; ring

theorem summable_norm_comp_absNorm (f : 𝓢(ℝ, ℂ)) {V : ℝ} (hV : 0 < V) :
    Summable fun v : {v : Ideal 𝓔 // v ≠ ⊥} => ‖f (absNorm v.1 / V)‖ := by
  obtain ⟨C, -, h⟩ := exists_sum_norm_comp_le f 0
  exact summable_of_sum_le (fun _ => norm_nonneg _) (c := C * V ^ 2) fun S => h V hV S

/-- Decay of the transformed sum over a finite set of ideals of norm at least `T`. -/
lemma exists_sum_norm_sqTransform_le (f : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ u : ℝ, 0 < u → ∀ T : ℝ, 1 ≤ T → ∀ S : Finset {v : Ideal 𝓔 // v ≠ ⊥},
      (∀ v ∈ S, T ≤ (absNorm v.1 : ℝ)) →
      u * ∑ v ∈ S, ‖sqTransform f (u * absNorm v.1)‖ ≤ C / (u * T) ^ (n + 1) := by
  obtain ⟨B, hB⟩ := exists_pow_mul_norm_gaoZhaoTransform_le f (2 * (n + 2))
  obtain ⟨K, hK0, hK⟩ := exists_sum_inv_pow_le n
  have hB0 : 0 ≤ max B 0 := le_max_right _ _
  refine ⟨max B 0 * K, by positivity, fun u hu T hT S hS => ?_⟩
  have hT0 : 0 < T := by linarith
  have h1 := hK T hT S hS
  have hpt : ∀ v ∈ S, ‖sqTransform f (u * absNorm v.1)‖ ≤
      max B 0 / u ^ (n + 2) * (1 / (absNorm v.1 : ℝ) ^ (n + 2)) := fun v _ => by
    have hv : (0 : ℝ) < absNorm v.1 := lt_of_lt_of_le one_pos (one_le_absNorm v.2)
    have hy : 0 < u * absNorm v.1 := by positivity
    have h := hB (√(u * absNorm v.1)) (Real.sqrt_nonneg _)
    rw [pow_mul, Real.sq_sqrt hy.le] at h
    have h2 : ‖sqTransform f (u * absNorm v.1)‖ ≤ max B 0 / (u * absNorm v.1) ^ (n + 2) := by
      rw [le_div_iff₀ (by positivity), mul_comm]
      exact (h.trans (le_max_left _ _))
    refine h2.trans (le_of_eq ?_)
    rw [mul_pow]
    field_simp
  calc u * ∑ v ∈ S, ‖sqTransform f (u * absNorm v.1)‖
      ≤ u * ∑ v ∈ S, max B 0 / u ^ (n + 2) * (1 / (absNorm v.1 : ℝ) ^ (n + 2)) := by
        gcongr with v hv
        exact hpt v hv
    _ = u * (max B 0 / u ^ (n + 2)) * ∑ v ∈ S, 1 / (absNorm v.1 : ℝ) ^ (n + 2) := by
        rw [← Finset.mul_sum, mul_assoc]
    _ ≤ u * (max B 0 / u ^ (n + 2)) * (K / T ^ (n + 1)) := by gcongr
    _ = max B 0 * K / (u * T) ^ (n + 1) := by
        rw [mul_pow]
        field_simp
        ring

/-! ### Möbius inversion over `d ∣ m` -/

lemma norm_absNorm_mul {r w : Ideal 𝓔} :
    ((absNorm (r * w) : ℕ) : ℝ) = absNorm r * absNorm w := by
  rw [map_mul, Nat.cast_mul]

open Classical in
/-- Formula (9): the sum over multiples of `r` is the sum at scale `V / N r`. -/
lemma tsum_ite_dvd_eq {r : Ideal 𝓔} (hr : r ≠ ⊥) (f : 𝓢(ℝ, ℂ)) {V : ℝ} :
    ∑' v : {v : Ideal 𝓔 // v ≠ ⊥}, (if r ∣ v.1 then f (absNorm v.1 / V) else 0) =
      ∑' w : {v : Ideal 𝓔 // v ≠ ⊥}, f (absNorm w.1 / (V / absNorm r)) := by
  classical
  have hNr : (0 : ℝ) < absNorm r := lt_of_lt_of_le one_pos (one_le_absNorm hr)
  let g : {v : Ideal 𝓔 // v ≠ ⊥} → {v : Ideal 𝓔 // v ≠ ⊥} :=
    fun w => ⟨r * w.1, mul_ne_zero hr w.2⟩
  have hg : Function.Injective g := fun x y h => by
    apply Subtype.ext
    exact mul_left_cancel₀ hr (congrArg Subtype.val h)
  rw [← hg.tsum_eq (f := fun v => if r ∣ v.1 then f (absNorm v.1 / V) else 0)]
  · refine tsum_congr fun w => ?_
    have : r ∣ (g w).1 := dvd_mul_right _ _
    simp only [this, ↓reduceIte, g, norm_absNorm_mul]
    congr 1
    field_simp
  · intro v hv
    have hdv : r ∣ v.1 := by
      by_contra h
      exact hv (by simp [h])
    obtain ⟨w, hw⟩ := hdv
    have hw0 : w ≠ ⊥ := by
      rintro rfl
      exact v.2 (by rw [hw, mul_bot])
    exact ⟨⟨w, hw0⟩, Subtype.ext hw.symm⟩

lemma coprimeSum_eq (f : 𝓢(ℝ, ℂ)) {m : Ideal 𝓔} (hm : Squarefree m) {V : ℝ} (hV : 0 < V) :
    coprimeSum f m V = ∑ d ∈ idealDivisors m, mu d *
      ∑' w : {v : Ideal 𝓔 // v ≠ ⊥}, f (absNorm w.1 / (V / absNorm d)) := by
  classical
  have hm0 : m ≠ ⊥ := hm.ne_zero
  have hsum : ∀ r : Ideal 𝓔, Summable fun v : {v : Ideal 𝓔 // v ≠ ⊥} =>
      mu r * if r ∣ v.1 then f (absNorm v.1 / V) else 0 := fun r => by
    refine Summable.of_norm_bounded (summable_norm_comp_absNorm f hV |>.mul_left ‖mu r‖)
      fun v => ?_
    rw [norm_mul]
    gcongr
    split_ifs <;> simp
  have hpt : ∀ v : {v : Ideal 𝓔 // v ≠ ⊥}, (if IsCoprime v.1 m then f (absNorm v.1 / V) else 0) =
      ∑ r ∈ idealDivisors m, mu r * if r ∣ v.1 then f (absNorm v.1 / V) else 0 := by
    intro v
    have := sum_mu_dvd_dvd hm (T := idealDivisors m)
      (fun r hr => (mem_idealDivisors hm0).mpr hr) (b := v.1)
    calc _ = (if IsCoprime v.1 m then (1 : ℂ) else 0) * f (absNorm v.1 / V) := by
          split_ifs <;> simp
      _ = _ := by
          rw [← this, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r hr => ?_
          have hrm := (mem_idealDivisors hm0).mp hr
          by_cases h : r ∣ v.1 <;> simp [h, hrm]
  unfold coprimeSum
  simp_rw [hpt]
  rw [Summable.tsum_finsetSum fun r _ => hsum r]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr0 : r ≠ ⊥ := fun h => by
    have := (mem_idealDivisors hm0).mp hr
    rw [h] at this
    exact hm0 (zero_dvd_iff.mp this)
  rw [tsum_mul_left, tsum_ite_dvd_eq hr0 f]

/-! ### The tail of a sum over nonzero ideals -/

lemma tsum_sub_sum_nonzeroUpTo (G : Ideal 𝓔 → ℂ)
    (hG : Summable fun j : {j : Ideal 𝓔 // j ≠ ⊥} => G j.1) {L : ℝ} (hL : 0 ≤ L) :
    ∑' j : {j : Ideal 𝓔 // j ≠ ⊥}, G j.1 - ∑ j ∈ BlockData.nonzeroUpTo L, G j =
      ∑' j : {j : Ideal 𝓔 // j ≠ ⊥}, if L < (absNorm j.1 : ℝ) then G j.1 else 0 := by
  classical
  set a : {j : Ideal 𝓔 // j ≠ ⊥} → ℂ := fun j => if (absNorm j.1 : ℝ) ≤ L then G j.1 else 0
  set b : {j : Ideal 𝓔 // j ≠ ⊥} → ℂ := fun j => if L < (absNorm j.1 : ℝ) then G j.1 else 0
  have hab : (fun j => G j.1) = a + b := by
    funext j
    simp only [a, b, Pi.add_apply]
    split_ifs with h1 h2 <;> first | (exfalso; linarith) | simp
  set s := (BlockData.nonzeroUpTo L).subtype (· ≠ ⊥)
  have hmem : ∀ j : {j : Ideal 𝓔 // j ≠ ⊥}, j ∈ s ↔ (absNorm j.1 : ℝ) ≤ L := fun j => by
    simp only [s, Finset.mem_subtype, BlockData.nonzeroUpTo, Finset.mem_erase,
      mem_idealsLe hL]
    simp [j.2]
  have ha : HasSum a (∑ j ∈ s, a j) := by
    refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
    have : ¬ (absNorm j.1 : ℝ) ≤ L := fun h => hj ((hmem j).mpr h)
    simp [a, this]
  have hb : Summable b := by
    have : b = (fun j => G j.1) - a := by rw [hab]; abel
    rw [this]
    exact hG.sub ha.summable
  have hsa : ∑ j ∈ s, a j = ∑ j ∈ BlockData.nonzeroUpTo L, G j := by
    rw [← Finset.sum_subtype_of_mem G (s := BlockData.nonzeroUpTo L) (p := (· ≠ ⊥))
      (fun x hx => (Finset.mem_erase.mp hx).1)]
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [a, (hmem j).mp hj]
  have h2 : HasSum (a + b) (∑ j ∈ s, a j + ∑' j, b j) := ha.add hb.hasSum
  rw [← hab] at h2
  rw [h2.tsum_eq, hsa]
  ring

/-! ### The cutoff bounds -/

lemma exists_tail_sqTransform_le (f : 𝓢(ℝ, ℂ)) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ u : ℝ, 0 < u → ∀ T : ℝ, 1 ≤ T →
      ∀ (P : {v : Ideal 𝓔 // v ≠ ⊥} → Prop) [DecidablePred P],
      (∀ j, P j → T ≤ (absNorm j.1 : ℝ)) →
      Summable (fun j : {v : Ideal 𝓔 // v ≠ ⊥} =>
        if P j then sqTransform f (u * absNorm j.1) else 0) ∧
      ‖(u : ℂ) * ∑' j : {v : Ideal 𝓔 // v ≠ ⊥},
        (if P j then sqTransform f (u * absNorm j.1) else 0)‖ ≤ C / (u * T) ^ (n + 1) := by
  obtain ⟨C, hC0, hC⟩ := exists_sum_norm_sqTransform_le f n
  refine ⟨C, hC0, fun u hu T hT P _ hP => ?_⟩
  have hbound : ∀ S : Finset {v : Ideal 𝓔 // v ≠ ⊥},
      ∑ j ∈ S, ‖if P j then sqTransform f (u * absNorm j.1) else 0‖ ≤
        C / (u * T) ^ (n + 1) / u := fun S => by
    rw [le_div_iff₀ hu, mul_comm]
    have h := hC u hu T hT (S.filter P) fun v hv => hP v (Finset.mem_filter.mp hv).2
    rw [Finset.sum_filter] at h
    refine le_trans (le_of_eq ?_) h
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have hsn : Summable fun j : {v : Ideal 𝓔 // v ≠ ⊥} =>
      ‖if P j then sqTransform f (u * absNorm j.1) else 0‖ :=
    summable_of_sum_le (fun _ => norm_nonneg _) hbound
  refine ⟨Summable.of_norm hsn, ?_⟩
  have h1 : ∑' j : {v : Ideal 𝓔 // v ≠ ⊥}, ‖if P j then sqTransform f (u * absNorm j.1) else 0‖ ≤
      C / (u * T) ^ (n + 1) / u := hsn.tsum_le_of_sum_le hbound
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu.le]
  calc u * ‖∑' j : {v : Ideal 𝓔 // v ≠ ⊥}, if P j then sqTransform f (u * absNorm j.1) else 0‖
      ≤ u * (C / (u * T) ^ (n + 1) / u) :=
        mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsn |>.trans h1) hu.le
    _ = C / (u * T) ^ (n + 1) := by field_simp

lemma inv_pow_le_rpow_neg {S H : ℝ} (hS : 1 ≤ S) {n : ℕ} (hn : H ≤ n + 1) :
    1 / S ^ (n + 1) ≤ S ^ (-H) := by
  have hS0 : 0 < S := by linarith
  rw [Real.rpow_neg hS0.le, ← one_div]
  refine one_div_le_one_div_of_le (Real.rpow_pos_of_pos hS0 _) ?_
  calc S ^ H ≤ S ^ ((n + 1 : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hS (by push_cast; exact hn)
    _ = S ^ (n + 1) := Real.rpow_natCast S _

lemma exists_term_le (f : 𝓢(ℝ, ℂ)) (H : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ a V S Y Z L : ℝ, 1 ≤ a → 0 < V → 1 ≤ S → 0 < Y → Y * S ≤ V →
      V * S ≤ Z → S * Z ≤ L * V →
      ‖(∑' w : {v : Ideal 𝓔 // v ≠ ⊥}, f (absNorm w.1 / (V / a))) -
        ((((V / a : ℝ) : ℂ) * zeroMode f)
          - (if Z < a then ((V / a : ℝ) : ℂ) * zeroMode f else 0)
          - (if a ≤ Z then f 0 / Nat.card 𝓔ˣ else 0)
          + (if Y < a ∧ a ≤ Z then ((V / a : ℝ) : ℂ) *
              ∑ j ∈ BlockData.nonzeroUpTo L, sqTransform f (V / a * absNorm j) else 0))‖
        ≤ C * S ^ (-H) := by
  classical
  set n : ℕ := ⌈H⌉₊ with hn
  have hHn : H ≤ n + 1 := (Nat.le_ceil H).trans (by linarith)
  obtain ⟨CA, hCA0, hCA⟩ := exists_sum_norm_comp_le f n
  obtain ⟨CB, hCB0, hCB⟩ := exists_tail_sqTransform_le f n
  refine ⟨CA + CB, by positivity, fun a V S Y Z L ha hV hS hY hYS hVS hSZ => ?_⟩
  have hS0 : 0 < S := by linarith
  have ha0 : 0 < a := by linarith
  have hu : 0 < V / a := by positivity
  have hZ : V * S ≤ Z := hVS
  have hSneg : 0 ≤ S ^ (-H) := Real.rpow_nonneg hS0.le _
  have hfin := inv_pow_le_rpow_neg hS hHn
  by_cases hZa : Z < a
  · -- (a): the sum is entirely remainder
    have hb : ((((V / a : ℝ) : ℂ) * zeroMode f)
          - (if Z < a then ((V / a : ℝ) : ℂ) * zeroMode f else 0)
          - (if a ≤ Z then f 0 / Nat.card 𝓔ˣ else 0)
          + (if Y < a ∧ a ≤ Z then ((V / a : ℝ) : ℂ) *
              ∑ j ∈ BlockData.nonzeroUpTo L, sqTransform f (V / a * absNorm j) else 0)) = 0 := by
      have h1 : ¬ a ≤ Z := not_le.mpr hZa
      simp [hZa, h1]
    rw [hb, sub_zero]
    have hsn := summable_norm_comp_absNorm f hu
    have h1 : ∑' w : {v : Ideal 𝓔 // v ≠ ⊥}, ‖f (absNorm w.1 / (V / a))‖ ≤
        CA * (V / a) ^ (n + 2) := hsn.tsum_le_of_sum_le fun S => hCA _ hu S
    have hu1 : V / a ≤ 1 / S := by
      rw [div_le_div_iff₀ ha0 hS0]; nlinarith
    have hup : (V / a) ^ (n + 2) ≤ 1 / S ^ (n + 1) := by
      calc (V / a) ^ (n + 2) ≤ (1 / S) ^ (n + 2) := pow_le_pow_left₀ hu.le hu1 _
        _ = 1 / S ^ (n + 2) := by rw [one_div_pow]
        _ ≤ 1 / S ^ (n + 1) :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ hS (by omega))
    calc ‖∑' w : {v : Ideal 𝓔 // v ≠ ⊥}, f (absNorm w.1 / (V / a))‖
        ≤ ∑' w : {v : Ideal 𝓔 // v ≠ ⊥}, ‖f (absNorm w.1 / (V / a))‖ :=
          norm_tsum_le_tsum_norm hsn
      _ ≤ CA * (1 / S ^ (n + 1)) := h1.trans (mul_le_mul_of_nonneg_left hup hCA0)
      _ ≤ CA * S ^ (-H) := mul_le_mul_of_nonneg_left hfin hCA0
      _ ≤ (CA + CB) * S ^ (-H) := by gcongr; linarith
  · have haZ : a ≤ Z := not_lt.mp hZa
    have hpois := hasSum_ideal_poisson f hu
    rw [hpois.tsum_eq]
    have hLS : S ^ 2 ≤ L := by
      by_contra h
      push Not at h
      nlinarith [mul_pos hV hS0]
    have hL1 : 1 ≤ L := le_trans (by nlinarith) hLS
    have hSA : S ≤ V / a * L := by
      rw [div_mul_eq_mul_div, le_div_iff₀ ha0]
      nlinarith
    by_cases hYa : Y < a
    · -- (c): cut at `N j ≤ L`
      have hP : ∀ j : {v : Ideal 𝓔 // v ≠ ⊥}, L < (absNorm j.1 : ℝ) → L ≤ absNorm j.1 :=
        fun j h => h.le
      obtain ⟨hsumm, hbd⟩ := hCB (V / a) hu L hL1 (fun j => L < (absNorm j.1 : ℝ)) hP
      have hG : Summable fun j : {v : Ideal 𝓔 // v ≠ ⊥} =>
          sqTransform f (V / a * absNorm j.1) := by
        obtain ⟨hs1, -⟩ := hCB (V / a) hu 1 le_rfl (fun _ => True) (fun j _ => one_le_absNorm j.2)
        simpa using hs1
      have key := tsum_sub_sum_nonzeroUpTo (fun j => sqTransform f (V / a * absNorm j)) hG
        (by linarith : 0 ≤ L)
      have hd : ∑' j : {v : Ideal 𝓔 // v ≠ ⊥}, sqTransform f (V / a * absNorm j.1) =
          ∑ j ∈ BlockData.nonzeroUpTo L, sqTransform f (V / a * absNorm j) +
          ∑' j : {v : Ideal 𝓔 // v ≠ ⊥},
            (if L < (absNorm j.1 : ℝ) then sqTransform f (V / a * absNorm j.1) else 0) := by
        rw [← key]; ring
      have hif : (Y < a ∧ a ≤ Z) := ⟨hYa, haZ⟩
      simp only [hZa, haZ, and_self, hif, ↓reduceIte]
      have e : ((V / a : ℝ) : ℂ) * zeroMode f - f 0 / Nat.card 𝓔ˣ +
            ↑(V / a) * ∑' j : {j : Ideal 𝓔 // j ≠ ⊥}, sqTransform f (V / a * absNorm j.1) -
          (((V / a : ℝ) : ℂ) * zeroMode f - 0 - f 0 / Nat.card 𝓔ˣ +
            ↑(V / a) * ∑ j ∈ BlockData.nonzeroUpTo L, sqTransform f (V / a * absNorm j)) =
          ((V / a : ℝ) : ℂ) * ∑' j : {v : Ideal 𝓔 // v ≠ ⊥},
            (if L < (absNorm j.1 : ℝ) then sqTransform f (V / a * absNorm j.1) else 0) := by
        rw [hd]; ring
      rw [e]
      refine hbd.trans ?_
      calc CB / (V / a * L) ^ (n + 1) ≤ CB / S ^ (n + 1) := by
            gcongr
        _ = CB * (1 / S ^ (n + 1)) := by ring
        _ ≤ CB * S ^ (-H) := mul_le_mul_of_nonneg_left hfin hCB0
        _ ≤ (CA + CB) * S ^ (-H) := by gcongr; linarith
    · -- (b): the transformed sum is entirely remainder
      have hif : ¬ (Y < a ∧ a ≤ Z) := fun h => hYa h.1
      have haY : a ≤ Y := not_lt.mp hYa
      obtain ⟨-, hbd⟩ := hCB (V / a) hu 1 le_rfl (fun _ => True)
        (fun j _ => one_le_absNorm j.2)
      simp only [hif, ↓reduceIte] at hbd ⊢
      simp only [hZa, haZ, ↓reduceIte] at hbd ⊢
      have hSu : S ≤ V / a := by
        rw [le_div_iff₀ ha0]; nlinarith
      have e : ((V / a : ℝ) : ℂ) * zeroMode f - f 0 / Nat.card 𝓔ˣ +
            ↑(V / a) * ∑' j : {j : Ideal 𝓔 // j ≠ ⊥}, sqTransform f (V / a * absNorm j.1) -
          (((V / a : ℝ) : ℂ) * zeroMode f - 0 - f 0 / Nat.card 𝓔ˣ + 0) =
          ↑(V / a) * ∑' j : {j : Ideal 𝓔 // j ≠ ⊥}, sqTransform f (V / a * absNorm j.1) := by
        ring
      rw [e]
      refine hbd.trans ?_
      calc CB / (V / a * 1) ^ (n + 1) ≤ CB / S ^ (n + 1) := by
            rw [mul_one]; gcongr
        _ = CB * (1 / S ^ (n + 1)) := by ring
        _ ≤ CB * S ^ (-H) := mul_le_mul_of_nonneg_left hfin hCB0
        _ ≤ (CA + CB) * S ^ (-H) := by gcongr; linarith

theorem exists_coprimeSum_sub_cutExpansion_le (f : 𝓢(ℝ, ℂ)) {H : ℝ} (_hH : 0 < H) :
    ∃ C ≥ (0 : ℝ), ∀ m : Ideal 𝓔, Squarefree m → ∀ V S Y Z L : ℝ, 0 < V → 1 ≤ S → 0 < Y →
      Y * S ≤ V → V * S ≤ Z → S * Z ≤ L * V →
      ‖coprimeSum f m V - cutExpansion f m V Y Z L‖ ≤
        C * (idealDivisors m).card * S ^ (-H) := by
  obtain ⟨C, hC0, hC⟩ := exists_term_le f H
  refine ⟨C, hC0, fun m hm V S Y Z L hV hS hY hYS hVS hSZ => ?_⟩
  have hm0 : m ≠ ⊥ := hm.ne_zero
  rw [coprimeSum_eq f hm hV, cutExpansion, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => C * S ^ (-H))
    fun d hd => ?_).trans (le_of_eq ?_))
  · have hd1 : (1 : ℝ) ≤ absNorm d := one_le_absNorm (fun h => by
      have := (mem_idealDivisors hm0).mp hd
      rw [h] at this
      exact hm0 (zero_dvd_iff.mp this))
    rw [← mul_sub, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (norm_mu_le d)).trans
      (hC _ V S Y Z L hd1 hV hS hY hYS hVS hSZ)
  · rw [Finset.sum_const, nsmul_eq_mul]
    ring

end Masullo.QRH.MeanSquare
