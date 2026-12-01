import Masullo.QRH.MeanSquare.FamilyPartition
import Masullo.QRH.MeanSquare.FamilySieveTransfer
import Masullo.QRH.MeanSquare.General.IdealCount

/-! # A sieve block twisted by a character of arbitrary conductor -/

noncomputable section
open Classical Ideal NumberField Finset
namespace Masullo.QRH.MeanSquare.Comparison

open General

variable {K : Type} [Field K] [NumberField K]
local notation "I" => Ideal (𝓞 K)
local notation "Char" => I →*₀ ℂ

/-- Count each column's energy on the row fibres allowed by [§5, (L5)](../../../docs/gl-sieve/linear.md#eq-l5). -/
private theorem bound_supported_fibres {α γ ι : Type*} {rows : Finset α} {cols : Finset γ}
    {H : α → γ → ℂ} (R : Finset ι) (key : α → ι) (active : ι → γ → Prop)
    [DecidableEq ι] [∀ i, DecidablePred (active i)] [∀ b, DecidablePred (fun i => active i b)]
    (hkey : ∀ a ∈ rows, key a ∈ R) (hzero : ∀ a ∈ rows, ∀ b ∈ cols, ¬ active (key a) b → H a b = 0)
    {B D : ℝ} (hB : 0 ≤ B) (hD : ∀ b ∈ cols, ((R.filter (active · b)).card : ℝ) ≤ D)
    (bound : ∀ r ∈ R, SieveBound (rows.filter (key · = r)) (cols.filter (active r)) H B) :
    SieveBound rows cols H (B * D) := by
  intro z
  have eqsum (r : ι) (a : α) (ha : a ∈ rows.filter (key · = r)) :
      (∑ b ∈ cols.filter (active r), z b * H a b) = ∑ b ∈ cols, z b * H a b := by
    apply sum_subset (filter_subset ..)
    intro b hb h
    rw [hzero a (mem_filter.mp ha).1 b hb (by simpa [(mem_filter.mp ha).2, hb] using h),mul_zero]
  rw [← sum_fiberwise_of_maps_to hkey]
  calc _ ≤ ∑ r ∈ R, B * ∑ b ∈ cols.filter (active r), ‖z b‖^2 := by
          apply sum_le_sum
          intro r hr
          exact (sum_congr rfl fun a ha => congrArg (fun v : ℂ => ‖v‖^2) (eqsum r a ha).symm).le.trans (bound r hr z)
       _ = B * ∑ b ∈ cols, (R.filter (active · b)).card * ‖z b‖^2 := by
          rw [← mul_sum]
          congr 1
          simp_rw [sum_filter]
          rw [sum_comm]
          apply sum_congr rfl
          intro b hb
          rw [← sum_filter, sum_const, nsmul_eq_mul]
       _ ≤ _ := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ hB
          rw [mul_sum]
          exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_right (hD b hb) (sq_nonneg _)

private lemma factor_dvd_index {s b : I} (hb : Squarefree b) :
    (indexParts s b).2 ∣ b := ⟨_,(indexParts_spec hb).1.trans (mul_comm ..)⟩

private lemma norm_le_of_dvd {u a : I} (ha : a ≠ 0) (hd : u ∣ a) : (absNorm u : ℝ) ≤ absNorm a := by
  exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr ha)) (map_dvd absNorm hd)

/-- Fix the S-part of the column and its quotient character. Splitting the rows
at the conductor of the quotient costs at most the largest divisor count of a
column. The conductor itself can be arbitrarily large. -/
theorem bound_twist_block_of_columns {c s : I} (hs : s ≠ 0) {χ β : I → Char} {f g : I → I}
    (hχ : QuadraticColumns c χ f) (hβ : IsQuadraticHeckeFamily s β g)
    (eval : UnramifiedTwistEvaluation K)
    (prime : ∀ t, Good s t → ∀ p : I, Prime p → IsCoprime p s → ¬p ∣ t → β t p ≠ 0)
    (mul : ∀ r v a, Good s (r*v) → IsCoprime a s → β (r*v) a = β r a * β v a)
    {M N B D : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hB : 0 ≤ B)
    (sieve : SieveBound (sieveIdeals s M) (sieveIdeals s N) (fun a b => β b a) B)
    {cols : Finset I} (hcols : cols ⊆ sieveIdeals c N)
    (divs : ∀ b ∈ cols, ((idealDivisors b).card : ℝ) ≤ D)
    (b₀ : I) {δ : Char} {d : I} (hδ : IsPrimitiveRayCharacter d δ) (sqδ : values δ ^ 2 = 1)
    (hk : ∀ b ∈ cols, twistKey s χ β b = (b₀,values δ)) :
    SieveBound (sieveIdeals c M) cols (fun a b => χ b a) ((divisors s).card * (B * D)) := by
  let t (b : I) := (indexParts s b).2
  let u (a : I) := (indexParts s a).2
  let r (a : I) := (indexParts d (u a)).1
  let h (a : I) := (indexParts d (u a)).2
  have col {b : I} (hb : b ∈ cols) : Good c b := ((mem_cutoff hN).mp (hcols hb)).2
  have tg {b : I} (hb : b ∈ cols) : Good s (t b) := by
    have hred := reduced_good (s := s) (col hb)
    exact ⟨hred.1,hred.2.of_mul_right_right⟩
  have ratio {b : I} (hb : b ∈ cols) : values δ = values (χ b) * values (β (t b)) :=
    (congrArg Prod.snd (hk b hb)).symm
  have row {a : I} (ha : a ∈ sieveIdeals c M) : Good c a := ((mem_cutoff hM).mp ha).2
  have ug {a : I} (ha : a ∈ sieveIdeals c M) : Good s (u a) := by
    have hred := reduced_good (s := s) (row ha)
    exact ⟨hred.1,hred.2.of_mul_right_right⟩
  apply SieveBound.of_row_fibres (divisors s) (fun a => (indexParts s a).1)
    (fun a ha => mem_divisors hs (indexParts_spec (row ha).1).2.1)
  intro a₀ _
  let rows := (sieveIdeals c M).filter (fun a => (indexParts s a).1 = a₀)
  have split {a : I} (ha : a ∈ rows) : a = a₀ * u a := by
    rw [← (mem_filter.mp ha).2]
    exact (indexParts_spec (row (mem_filter.mp ha).1).1).1
  have split' {a : I} (ha : a ∈ rows) := indexParts_spec (m := d) (ug (mem_filter.mp ha).1).1
  apply bound_supported_fibres (idealDivisors d) r (fun e b => e ∣ t b)
    (fun a ha => (mem_idealDivisors hδ.1.1).mpr (split' ha).2.1) _ hB
  · intro b hb
    refine le_trans ?_ (divs b hb)
    exact_mod_cast card_le_card (show (idealDivisors d).filter (fun e => e ∣ t b) ⊆ idealDivisors b from
      fun e he => (mem_idealDivisors (col hb).1.ne_zero).mpr
        ((mem_filter.mp he).2.trans (factor_dvd_index (s := s) (col hb).1)))
  · intro e _
    let v (b : I) := if hdiv : e ∣ t b then hdiv.choose else 1
    let active := cols.filter (fun b => e ∣ t b)
    have tv {b : I} (hb : b ∈ active) : t b = e * v b := by
      have hd := (mem_filter.mp hb).2
      simpa only [v,dite_eq_left hd] using hd.choose_spec
    have es {b : I} (hb : b ∈ active) : Good s (e * v b) := tv hb ▸ tg (mem_filter.mp hb).1
    have goodrow {a : I} (ha : a ∈ rows.filter (r · = e)) :
        a = (a₀*e) * h a ∧ h a ∈ sieveIdeals s M ∧ IsCoprime (h a) d := by
      obtain ⟨ha,he⟩ := mem_filter.mp ha
      have ha' := (mem_filter.mp ha).1
      have hu : u a = e * h a := (split' ha).1.trans (congrArg (· * h a) he)
      have eq : a = (a₀*e) * h a := by conv_lhs => rw [split ha,hu,← mul_assoc]
      have hg := hu ▸ ug ha'
      exact ⟨eq,(mem_cutoff hM).mpr ⟨(norm_le_of_dvd (row ha').1.ne_zero ⟨_,eq.trans (mul_comm ..)⟩).trans
        ((mem_cutoff hM).mp ha').1,hg.1.of_mul_right,hg.2.of_mul_left_right⟩,(split' ha).2.2⟩
    let phase (j : I) := δ j * β e j
    apply SieveBound.of_common_row_factor (c := s) (β := fun b => β (v b)) hB h (a₀*e) phase
      (fun _ ha => (goodrow ha).1) (fun _ ha => (goodrow ha).2.1)
    · intro a ha b hb
      have hb' := (mem_filter.mp hb).1
      have jg := ((mem_cutoff hM).mp (goodrow ha).2.1).2
      have eq : values (χ b) = values (β (t b)) * values δ := by
        rw [ratio hb']
        linear_combination -(values (χ b)) * (values_sq hβ (tg hb'))
      rw [eval_product eval (hχ _ (col hb').1 (col hb').2).1 (hβ.1 _ (tg hb').1 (tg hb').2).1
        hδ eq jg.1.ne_zero (goodrow ha).2.2,tv hb,mul _ _ _ (es hb) jg.2]
      dsimp only [phase]
      ring
    · intro a ha
      obtain ⟨ha',her⟩ := mem_filter.mp ha
      have hu' : u a = e * h a := (split' ha').1.trans (congrArg (· * h a) her)
      have hg := hu' ▸ ug (mem_filter.mp ha').1
      dsimp only [phase]
      rw [norm_mul]
      exact (mul_le_of_le_one_right (norm_nonneg _)
        (norm_family_eval_le_one hβ ⟨hg.1.of_mul_left,hg.2.of_mul_left_left⟩ _)).trans
        (norm_le_of_germ_sq eval hδ sqδ _)
    · exact fun b hb => hχ.norm_le (col (mem_filter.mp hb).1) _
    · apply SieveBound.reindex_columns sieve v (fun j => b₀ * (e*j))
      · intro b hb
        have hb' := (mem_filter.mp hb).1
        have hg := es hb
        have hdv : v b ∣ b := (show v b ∣ t b from ⟨_,(tv hb).trans (mul_comm ..)⟩).trans
          (factor_dvd_index (s := s) (col hb').1)
        exact (mem_cutoff hN).mpr ⟨(norm_le_of_dvd (col hb').1.ne_zero hdv).trans
          ((mem_cutoff hN).mp (hcols hb')).1,hg.1.of_mul_right,hg.2.of_mul_left_right⟩
      · intro b hb
        have hb' := (mem_filter.mp hb).1
        have hd : (indexParts s b).1 = b₀ := congrArg Prod.fst (hk b hb')
        rw [← tv hb,← hd]
        exact (indexParts_spec (col hb').1).1.symm
  · intro a ha b hb hnd
    by_contra hn
    apply hnd
    have ug' := ug (mem_filter.mp ha).1
    have hu : u a = r a * h a := (split' ha).1
    have rg := hu ▸ ug'
    apply dvd_of_prime_support rg.1.of_mul_left
    intro p hp hpr
    by_contra hpt
    have hpβ := prime _ (tg hb) p hp (rg.2.of_mul_left_left.of_isCoprime_of_dvd_left hpr) hpt
    have hd : p ∣ d := hpr.trans (split' ha).2.1
    have hpδ : δ p = 0 := by
      by_contra hne
      exact hp.not_isUnit (isCoprime_self.mp (((hδ.1.2.1 p).mp hne).2.of_isCoprime_of_dvd_right hd))
    have hua : u a ∣ a := factor_dvd_index (row (mem_filter.mp ha).1).1
    rw [hu] at hua
    have hpd : p ∣ a := hpr.trans ((dvd_mul_right _ _).trans hua)
    obtain ⟨w,hw⟩ := hpd
    rw [hw,map_mul] at hn
    have ev := eval_product eval hδ (hχ _ (col hb).1 (col hb).2).1 (hβ.1 _ (tg hb).1 (tg hb).2).1
      (ratio hb) hp.ne_zero (((hβ.1 _ (tg hb).1 (tg hb).2).1.1.2.1 p).mp hpβ).2
    exact (mul_ne_zero (left_ne_zero_of_mul hn) hpβ) (ev.symm.trans hpδ)

theorem bound_twist_block {c s : I} (hs : s ≠ 0) {χ β : I → Char} {f g : I → I}
    (hχ : IsQuadraticHeckeFamily c χ f) (hβ : IsQuadraticHeckeFamily s β g)
    (eval : UnramifiedTwistEvaluation K)
    (prime : ∀ t, Good s t → ∀ p : I, Prime p → IsCoprime p s → ¬p ∣ t → β t p ≠ 0)
    (mul : ∀ r v a, Good s (r*v) → IsCoprime a s → β (r*v) a = β r a * β v a)
    {M N B D : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N) (hB : 0 ≤ B)
    (sieve : SieveBound (sieveIdeals s M) (sieveIdeals s N) (fun a b => β b a) B)
    {cols : Finset I} (hcols : cols ⊆ sieveIdeals c N)
    (divs : ∀ b ∈ cols, ((idealDivisors b).card : ℝ) ≤ D)
    (b₀ : I) {δ : Char} {d : I} (hδ : IsPrimitiveRayCharacter d δ) (sqδ : values δ ^ 2 = 1)
    (hk : ∀ b ∈ cols, twistKey s χ β b = (b₀,values δ)) :
    SieveBound (sieveIdeals c M) cols (fun a b => χ b a) ((divisors s).card * (B * D)) :=
  bound_twist_block_of_columns hs hχ.1 hβ eval prime mul hM hN hB sieve hcols divs b₀ hδ sqδ hk

/-- Linear transfer from a fixed comparison with multiplicative entries and
exact prime support off its modulus. -/
theorem familySieve_recurrent {c s : I} (hc : c ≠ 0) (hs : s ≠ 0)
    (twists : FiniteQuadraticTwists (c*s)) (eval : UnramifiedTwistEvaluation K)
    {β : I → Char} {g : I → I} (hβ : IsQuadraticHeckeFamily s β g)
    (prime : ∀ t, Good s t → ∀ p : I, Prime p → IsCoprime p s → ¬p ∣ t → β t p ≠ 0)
    (mul : ∀ r v a, Good s (r*v) → IsCoprime a s → β (r*v) a = β r a * β v a)
    (sieve : FamilySieve s β) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ (χ : I → Char) (f : I → I), RecurrentComparison c χ f →
      ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
        SieveBound (sieveIdeals c M) (sieveIdeals c N) (fun a b => χ b a)
          (C * signRowCount c χ * (M*N)^ε * (M+N)) := by
  let η := ε / 2
  have hη : 0 < η := half_pos hε
  obtain ⟨A,hA⟩ := card_twistKeys_recurrent hc hs twists eval hβ
  obtain ⟨T,hT,hdiv⟩ := card_idealDivisors_le (k := K) hη
  obtain ⟨C,hC,hbound⟩ := sieve η hη
  refine ⟨A * ((divisors s).card : ℝ) * C * T, by positivity, ?_⟩
  intro χ f hχ M N hM hN
  have hM₀ := zero_le_one.trans hM
  have hN₀ := zero_le_one.trans hN
  let F := sieveIdeals c N
  let key := twistKey s χ β
  let B := C * (M*N)^η * (M+N)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hg {b : I} (hb : b ∈ F) : Good c b := ((mem_cutoff hN₀).mp hb).2
  have block (j : I × PrimeGerm K) (hj : j ∈ F.image key) :
      SieveBound (sieveIdeals c M) (F.filter (key · = j)) (fun a b => χ b a)
        ((divisors s).card * (B * (T * N^η))) := by
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hj
    have ht := reduced_good (s := s) (hg hb)
    have ht' : Good s (indexParts s b).2 := ⟨ht.1,ht.2.of_mul_right_right⟩
    obtain ⟨d,δ,hδ,he⟩ := exists_primitive_product (hχ.columns _ (hg hb).1 (hg hb).2).1.1
      (hβ.1 _ ht'.1 ht'.2).1.1
    apply bound_twist_block_of_columns hs hχ.columns hβ eval prime mul hM₀ hN₀ hB (hbound M N hM hN)
      (filter_subset ..) _ (indexParts s b).1 hδ
    · rw [he,mul_pow,hχ.columns.values_sq (hg hb),values_sq hβ ht',one_mul]
    · intro a ha
      exact (mem_filter.mp ha).2.trans (Prod.ext rfl he.symm)
    · intro a ha
      have ha' := (mem_filter.mp ha).1
      exact (hdiv _ (hg ha').1.ne_zero).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Nat.cast_nonneg _) ((mem_cutoff hN₀).mp ha').1 hη.le) hT)
  apply (SieveBound.of_col_fibres (F.image key) key (fun b hb => mem_image_of_mem key hb) block).mono
  have hcount : ((F.image key).card : ℝ) ≤ (A : ℝ) * signRowCount c χ := by
    exact_mod_cast hA χ f hχ F (fun _ hb => hg hb)
  have hpow : N^η ≤ (M*N)^η := Real.rpow_le_rpow hN₀ (le_mul_of_one_le_left hN₀ hM) hη.le
  calc _ ≤ (A * (signRowCount c χ : ℝ)) * ((divisors s).card * (B * (T * (M*N)^η))) := by gcongr
       _ = _ := by
         have hadd : (M*N)^η * (M*N)^η = (M*N)^ε := by
           rw [← Real.rpow_add (by positivity : 0 < M*N)]
           congr 1
           dsimp [η]; ring
         dsimp only [B]
         linear_combination (A : ℝ) * (signRowCount c χ : ℝ) * ((divisors s).card : ℝ) *
           C * T * (M+N) * hadd

theorem familySieve_linear {c s : I} (hc : c ≠ 0) (hs : s ≠ 0)
    (twists : FiniteQuadraticTwists (c*s)) (eval : UnramifiedTwistEvaluation K)
    {β : I → Char} {g : I → I} (hβ : IsQuadraticHeckeFamily s β g)
    (prime : ∀ t, Good s t → ∀ p : I, Prime p → IsCoprime p s → ¬p ∣ t → β t p ≠ 0)
    (mul : ∀ r v a, Good s (r*v) → IsCoprime a s → β (r*v) a = β r a * β v a)
    (sieve : FamilySieve s β) {ε : ℝ} (hε : 0 < ε) :
    ∃ C ≥ (0 : ℝ), ∀ (χ : I → Char) (f : I → I), IsQuadraticHeckeFamily c χ f →
      ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
        SieveBound (sieveIdeals c M) (sieveIdeals c N) (fun a b => χ b a)
          (C * signRowCount c χ * (M*N)^ε * (M+N)) :=
  (familySieve_recurrent hc hs twists eval hβ prime mul sieve hε).imp fun _ h =>
    ⟨h.1, fun χ f family => h.2 χ f (recurrentComparison_of_quadratic eval hc family)⟩

end Masullo.QRH.MeanSquare.Comparison
