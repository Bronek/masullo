import Masullo.QRH.MeanSquare.General.IdealCount

/-! # Rapidly decreasing tails over integral ideals -/

noncomputable section

open Classical NumberField Ideal Finset

namespace Masullo.QRH.MeanSquare.General

variable (k : Type) [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
local notation "𝓘₊" => {a : 𝓘 // a ≠ 0}

lemma exists_sum_inv_pow_le (n : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ T : ℝ, 1 ≤ T → ∀ S : Finset {v : 𝓘 // v ≠ ⊥},
      (∀ v ∈ S, T ≤ (absNorm v.1 : ℝ)) →
      ∑ v ∈ S, 1 / (absNorm v.1 : ℝ) ^ (n + 2) ≤ K / T ^ (n + 1) := by
  classical
  obtain ⟨K, hK⟩ := exists_card_idealsLe_le k
  have hK0 : 0 ≤ K := by
    have := hK 1 le_rfl
    have := (Nat.cast_nonneg (idealsLe k 1 : Finset (𝓘)).card : (0 : ℝ) ≤ _)
    linarith
  refine ⟨2 ^ (n + 3) * K, by positivity, fun T hT S hS => ?_⟩
  have hT0 : 0 < T := by linarith
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt
    (∑ v ∈ S, (absNorm v.1 : ℝ) / T) (by norm_num : (1 : ℝ) < 2)
  set ρ : ℝ := (1 / 2) ^ (n + 2) with hρ
  set ind : ℕ → {v : 𝓘 // v ≠ ⊥} → ℝ :=
    fun m v => if (absNorm v.1 : ℝ) ≤ 2 ^ m * T then 1 else 0 with hind
  have hpt : ∀ v ∈ S, 1 / (absNorm v.1 : ℝ) ^ (n + 2) ≤
      2 ^ (n + 2) / T ^ (n + 2) * ∑ m ∈ Finset.range (M + 1), ρ ^ m * ind m v := by
    intro v hv
    set x : ℝ := ((absNorm v.1 : ℕ) : ℝ) with hx
    have hxT : T ≤ x := hS v hv
    have hx0 : 0 < x := by linarith
    have hxM : x ≤ 2 ^ M * T := by
      have : x / T ≤ 2 ^ M :=
        (Finset.single_le_sum (f := fun v : {v : 𝓘 // v ≠ ⊥} => (absNorm v.1 : ℝ) / T)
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
    exact_mod_cast Finset.card_le_card_of_injOn (fun v : {v : 𝓘 // v ≠ ⊥} => v.1)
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

/-- Power decay at infinity of a test on positive norms. -/
def RapidAtInfinity (f : ℝ → ℂ) : Prop :=
  ∀ n : ℕ, ∃ C ≥ (0 : ℝ), ∀ x : ℝ, 1 ≤ x → ‖f x‖ ≤ C / x^n

/-- A smoothed tail over any subset of the ideals of norm at least `T`, in the
range where all arguments are at least one. The bound is uniform in the subset. -/
theorem weightedIdealTail_le {f : ℝ → ℂ} (hf : RapidAtInfinity f) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ u T : ℝ, 0 < u → 1 ≤ T → 1 ≤ u*T →
      ∀ (P : 𝓘₊ → Prop) [DecidablePred P], (∀ a, P a → T ≤ absNorm a.val) →
      ∀ w : 𝓘₊ → ℂ, (∀ a, ‖w a‖ ≤ 1) →
      let g := fun a : 𝓘₊ => if P a then w a * f (u*absNorm a.val) else 0
      Summable g ∧ u * ‖∑' a, g a‖ ≤ C / (u*T)^(n+1) := by
  obtain ⟨B,hB,hf⟩ := hf (n+2)
  obtain ⟨A,hA,ha⟩ := exists_sum_inv_pow_le k n
  refine ⟨B*A,by positivity,?_⟩
  intro u T hu hT harg P _ hP w hw g
  have bound (S : Finset 𝓘₊) : ∑ j ∈ S, ‖g j‖ ≤ B*A / (u*T)^(n+1) / u := by
    have hp (a : 𝓘₊) (ha : P a) : ‖f (u*absNorm a.val)‖ ≤
        (B/u^(n+2)) * (1/(absNorm a.val : ℝ)^(n+2)) := by
      refine (hf _ (harg.trans (mul_le_mul_of_nonneg_left (hP a ha) hu.le))).trans_eq ?_
      rw [mul_pow]
      ring
    calc _ ≤ ∑ j ∈ S.filter P, ‖f (u*absNorm j.val)‖ := by
             rw [sum_filter]
             apply sum_le_sum
             intro a _
             by_cases h : P a
             · simpa only [g, h, ↓reduceIte, norm_mul] using
                 mul_le_of_le_one_left (norm_nonneg (f (u*absNorm a.val))) (hw a)
             · simp [g,h]
         _ ≤ ∑ j ∈ S.filter P, (B/u^(n+2)) * (1/(absNorm j.val : ℝ)^(n+2)) :=
             sum_le_sum fun _ hj => hp _ (mem_filter.mp hj).2
         _ ≤ (B/u^(n+2))*(A/T^(n+1)) := by rw [← mul_sum]; gcongr; exact ha T hT _ fun a h => hP a (mem_filter.mp h).2
         _ = _ := by rw [mul_pow]; field_simp; ring
  have hs := summable_of_sum_le (fun j => norm_nonneg (g j)) bound
  refine ⟨hs.of_norm, ?_⟩
  have h := (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_of_sum_le bound)
  rwa [le_div_iff₀ hu, mul_comm] at h

/-- A smoothed tail over any subset of the ideals of norm at least `T`, in the
range where all arguments are at least one. The bound is uniform in the subset. -/
theorem idealTail_le {f : ℝ → ℂ} (hf : RapidAtInfinity f) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ u T : ℝ, 0 < u → 1 ≤ T → 1 ≤ u*T →
      ∀ (P : 𝓘₊ → Prop) [DecidablePred P], (∀ a, P a → T ≤ absNorm a.val) →
      let g := fun a : 𝓘₊ => if P a then f (u*absNorm a.val) else 0
      Summable g ∧ u * ‖∑' a, g a‖ ≤ C / (u*T)^(n+1) := by
  obtain ⟨C,hC,h⟩ := weightedIdealTail_le k hf n
  exact ⟨C,hC,fun u T hu hT harg P _ hP => by
    simpa only [one_mul] using h u T hu hT harg P hP (fun _ => 1) (fun _ => by simp)⟩

end Masullo.QRH.MeanSquare.General
