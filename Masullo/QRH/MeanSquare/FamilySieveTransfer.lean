import Masullo.QRH.MeanSquare.FamilyComparison
import Masullo.QRH.MeanSquare.SieveIteration

/-! # Transferring the squarefree large sieve between Definition 1 families -/

open Ideal NumberField Finset
noncomputable section

namespace Masullo.QRH.MeanSquare.Comparison

variable {K : Type} [Field K] [NumberField K]
local notation "I" => Ideal (𝓞 K)
local notation "Char" => I →*₀ ℂ

/-- The full-cutoff sieve with a constant depending on the given family. -/
def FamilySieve (c : I) (χ : I → Char) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
    SieveBound (sieveIdeals c M) (sieveIdeals c N) (fun a b => χ b a)
      (C * (M*N)^ε * (M+N))

private lemma mem_box {c a : I} {M : ℝ} :
    a ∈ sieveIdeals c M ↔ absNorm a ≤ ⌊M⌋₊ ∧ Good c a := by
  classical
  simp only [sieveIdeals, mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Good]

omit [NumberField K] in
lemma QuadraticColumns.norm_le {χ : I → Char} {c b : I} {f : I → I}
    (h : QuadraticColumns c χ f) (hb : Good c b) (a : I) : ‖χ b a‖ ≤ 1 := by
  by_cases hz : χ b a = 0
  · simp [hz]
  obtain ⟨hp, hs⟩ := h _ hb.1 hb.2
  obtain ⟨ha, hc⟩ := (hp.1.2.1 a).mp hz
  rcases sq_eq_one_iff.mp (hs _ ha hc) with e | e <;> simp [e]

omit [NumberField K] in
lemma norm_family_eval_le_one {χ : I → Char} {c b : I} {f : I → I}
    (h : IsQuadraticHeckeFamily c χ f) (hb : Good c b) (a : I) : ‖χ b a‖ ≤ 1 :=
  QuadraticColumns.norm_le h.1 hb a

/-- For rows `a = s * t a` with fixed `s`, absorb the column values at `s`
into the coefficients and the common phase at `t a` into each row. -/
lemma SieveBound.of_common_row_factor {c : I} {χ β : I → Char} {M : ℝ} {B : ℝ} (hB : 0 ≤ B)
    {rows cols : Finset I} (t : I → I) (s : I) (phase : I → ℂ)
    (hst : ∀ a ∈ rows, a = s * t a) (ht : ∀ a ∈ rows, t a ∈ sieveIdeals c M)
    (he : ∀ a ∈ rows, ∀ b ∈ cols, χ b (t a) = β b (t a) * phase (t a))
    (hu : ∀ a ∈ rows, ‖phase (t a)‖ ≤ 1) (hv : ∀ b ∈ cols, ‖χ b s‖ ≤ 1)
    (hsieve : SieveBound (sieveIdeals c M) cols (fun a b => β b a) B) :
    SieveBound rows cols (fun a b => χ b a) B := by
  classical
  intro z
  let w (b : I) := z b * χ b s
  let F (r : I) := ‖∑ b ∈ cols, w b * β b r‖^2
  have hi : (rows : Set I).InjOn t := by
    intro a ha a' ha' e
    exact (hst a ha).trans ((congrArg (s * ·) e).trans (hst a' ha').symm)
  have hw : ∑ b ∈ cols, ‖w b‖^2 ≤ ∑ b ∈ cols, ‖z b‖^2 := by
    apply sum_le_sum
    intro b hb
    apply pow_le_pow_left₀ (norm_nonneg _) _ 2
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hv b hb)
  calc ∑ a ∈ rows, ‖∑ b ∈ cols, z b * χ b a‖^2 ≤ ∑ a ∈ rows, F (t a) := by
         apply sum_le_sum
         intro a ha
         have e : (∑ b ∈ cols, z b * χ b a) =
             (∑ b ∈ cols, w b * β b (t a)) * phase (t a) := by
           rw [sum_mul]
           apply sum_congr rfl
           intro b hb
           conv_lhs => rw [hst a ha, map_mul, he a ha b hb]
           dsimp [w]; ring
         rw [e, norm_mul]
         exact pow_le_pow_left₀ (by positivity) (mul_le_of_le_one_right (norm_nonneg _) (hu a ha)) 2
       _ = ∑ r ∈ rows.image t, F r := (sum_image hi).symm
       _ ≤ ∑ r ∈ sieveIdeals c M, F r := sum_le_sum_of_subset_of_nonneg
          (image_subset_iff.mpr ht) (fun _ _ _ => sq_nonneg _)
       _ ≤ _ := (hsieve w).trans (mul_le_mul_of_nonneg_left hw hB)

/-- Reindex columns within a part on which the removed divisor is fixed. -/
theorem SieveBound.reindex_columns {α γ δ : Type*} {rows : Finset α} {cols : Finset γ}
    {full : Finset δ} {H : α → δ → ℂ} {B : ℝ} (h : SieveBound rows full H B)
    (t : γ → δ) (restore : δ → γ) (ht : ∀ b ∈ cols, t b ∈ full)
    (hleft : ∀ b ∈ cols, restore (t b) = b) : SieveBound rows cols (fun a b => H a (t b)) B := by
  classical
  have inj : (cols : Set γ).InjOn t := by
    intro b hb b' hb' e
    rw [← hleft b hb, e, hleft b' hb']
  intro z
  have hw := (h.restrict Subset.rfl (image_subset_iff.mpr ht)) (fun v => z (restore v))
  simp only [sum_image inj] at hw
  have eqrow (a : α) : (∑ b ∈ cols, z (restore (t b)) * H a (t b)) =
      ∑ b ∈ cols, z b * H a (t b) :=
    sum_congr rfl fun b hb => by rw [hleft b hb]
  simp_rw [eqrow] at hw
  rwa [sum_congr rfl (g := fun b => ‖z b‖ ^ 2) (fun b hb => by rw [hleft b hb])] at hw

/-- A fixed Definition 1 family inherits the full-cutoff bound from any other
Definition 1 family, with either nonzero modulus. The finite column partition
depends on the families. Rows are split at the conductors of its representatives. -/
theorem familySieve_acrossModuli (tame : SquarefreeConductorQuotients K)
    (eval : UnramifiedTwistEvaluation K) {c m : I} (hc : c ≠ 0) (hm : m ≠ 0)
    {χ β : I → Char} {f g : I → I} (hχ : IsQuadraticHeckeFamily c χ f)
    (hβ : IsQuadraticHeckeFamily m β g) (sieve : FamilySieve m β) : FamilySieve c χ := by
  classical
  obtain ⟨R, hR, hrep⟩ := representativesAcrossModuli tame hc hm hχ hβ
  let red (b : I) := (indexParts m b).2
  have hred {b : I} (hb : Good c b) : Good m (red b) := by
    obtain ⟨he, _, hcop⟩ := indexParts_spec (m := m) hb.1
    exact ⟨(he ▸ hb.1).of_mul_right, hcop⟩
  let P := m * ∏ d ∈ R, f d * g (red d)
  have hP : P ≠ 0 := mul_ne_zero hm (prod_ne_zero_iff.mpr fun d hd =>
    mul_ne_zero (hχ.1 _ (hR d hd).1 (hR d hd).2).1.1.1
      (hβ.1 _ (hred (hR d hd)).1 (hred (hR d hd)).2).1.1.1)
  let key (b : I) := if hb : Good c b then (hrep b hb).choose else 1
  have hkey {b : I} (hb : Good c b) := (hrep b hb).choose_spec
  have split (a : I) : ∃ s t : I, Squarefree a → a = s*t ∧ s ∣ P ∧ IsCoprime t P := by
    by_cases h : Squarefree a
    · obtain ⟨s, t, he⟩ := split_squarefree P h
      exact ⟨s, t, fun _ => he⟩
    · exact ⟨1, a, fun ha => (h ha).elim⟩
  choose s t hst using split
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := sieve ε hε
  refine ⟨(R.card * ((divisors P).card : ℝ)) * C, by positivity, ?_⟩
  intro M N hM hN
  let B := C * (M*N)^ε * (M+N)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have bound : SieveBound (sieveIdeals c M) (sieveIdeals c N) (fun a b => χ b a)
      (R.card * ((divisors P).card * B)) := by
    apply SieveBound.of_col_fibres R key
    · intro b hb
      have hg := (mem_box.mp hb).2
      simpa only [key, dite_eq_left hg] using (hkey hg).1
    intro d hd
    apply SieveBound.of_row_fibres (divisors P) s
    · intro a ha
      exact mem_divisors hP (hst a (mem_box.mp ha).2.1).2.1
    intro e _
    let phase (r : I) := χ d r * β (red d) r
    have row {a : I} (ha : a ∈ (sieveIdeals c M).filter (s · = e)) :
        a = e*t a ∧ t a ∈ sieveIdeals m M ∧ IsCoprime (t a) P := by
      obtain ⟨ha, hes⟩ := mem_filter.mp ha
      obtain ⟨hn, hsf, hca⟩ := mem_box.mp ha
      obtain ⟨hsplit, _, hcp⟩ := hst a hsf
      rw [hes] at hsplit
      have hdvd : t a ∣ a := ⟨e, hsplit.trans (mul_comm ..)⟩
      have hne : absNorm a ≠ 0 := absNorm_eq_zero_iff.not.mpr hsf.ne_zero
      exact ⟨hsplit, mem_box.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (map_dvd absNorm hdvd)).trans hn,
        hsf.squarefree_of_dvd hdvd, hcp.of_isCoprime_of_dvd_right (dvd_mul_right ..)⟩, hcp⟩
    apply SieveBound.of_common_row_factor (β := fun b => β (red b)) hB t e phase
      (fun _ ha => (row ha).1) (fun _ ha => (row ha).2.1)
    · intro a ha b hb
      obtain ⟨hb, hbd⟩ := mem_filter.mp hb
      have hgb := (mem_box.mp hb).2
      have hgd : Good c d := hR d hd
      have eqr := (hkey hgb).2
      simp only [key, dite_eq_left hgb] at hbd
      rw [hbd] at eqr
      have he : values (χ d) * values (β (red d)) = values (χ b) * values (β (red b)) := eqr.2
      have eqv : values (χ b) = values (β (red b)) * values (χ d) * values (β (red d)) := by
        calc _ = values (β (red b)) * (values (χ b) * values (β (red b))) := by
                    calc _ = values (χ b) * (values (β (red b)))^2 := by rw [values_sq hβ (hred hgb), mul_one]
                         _ = _ := by ring
             _ = _ := by rw [← he]; ring
      have hcp := (row ha).2.2.of_isCoprime_of_dvd_right
        ((dvd_prod_of_mem (fun i => f i * g (red i)) hd).trans (dvd_mul_left _ m))
      simpa only [phase, mul_assoc] using eval _ _ _ _ _ _ _ _
        (hχ.1 _ hgb.1 hgb.2).1 (hβ.1 _ (hred hgb).1 (hred hgb).2).1
        (hχ.1 _ hgd.1 hgd.2).1 (hβ.1 _ (hred hgd).1 (hred hgd).2).1 eqv _ hcp
    · intro a _
      dsimp only [phase]
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _) (norm_family_eval_le_one hβ (hred (hR d hd)) _)).trans
        (norm_family_eval_le_one hχ (hR d hd) _)
    · intro b hb
      exact norm_family_eval_le_one hχ (mem_box.mp (mem_filter.mp hb).1).2 _
    · apply SieveBound.reindex_columns (hbound M N hM hN) red ((indexParts m d).1 * ·)
      · intro b hb
        obtain ⟨hn, hg⟩ := mem_box.mp (mem_filter.mp hb).1
        have he := (indexParts_spec (m := m) hg.1).1
        have hdvd : red b ∣ b := ⟨_, he.trans (mul_comm ..)⟩
        exact mem_box.mpr ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hg.1.ne_zero))
          (map_dvd absNorm hdvd)).trans hn, hred hg⟩
      · intro b hb
        obtain ⟨hb, hbd⟩ := mem_filter.mp hb
        have hg := (mem_box.mp hb).2
        have eqs := (hkey hg).2.1
        simp only [key, dite_eq_left hg] at hbd
        rw [hbd] at eqs
        exact (congrArg (· * red b) eqs.symm).trans (indexParts_spec (m := m) hg.1).1.symm
  convert bound using 1
  dsimp only [B]
  ring

/-- The common-modulus case. -/
theorem familySieve_of_comparison (tame : SquarefreeConductorQuotients K)
    (eval : UnramifiedTwistEvaluation K) {c : I} (hc : c ≠ 0)
    {χ β : I → Char} {f g : I → I} (hχ : IsQuadraticHeckeFamily c χ f)
    (hβ : IsQuadraticHeckeFamily c β g) (sieve : FamilySieve c β) : FamilySieve c χ :=
  familySieve_acrossModuli tame eval hc hc hχ hβ sieve

end Masullo.QRH.MeanSquare.Comparison
