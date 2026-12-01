import Masullo.QRH.MeanSquare.General.DivisorSums
import Masullo.QRH.MeanSquare.Sieve

/-! # Divisor separation for a multiplicative quadratic sieve matrix -/

noncomputable section

open Classical

open NumberField Ideal Finset UniqueFactorizationMonoid

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓞ₖ" => 𝓞 k
local notation "𝓘" => Ideal 𝓞ₖ


/-- The matrix facts about good rows needed to remove a divisor from a column. -/
structure MultiplicativeEntries (s : 𝓘) (H : 𝓘 → 𝓘 → ℂ) : Prop where
  norm_le : ∀ a b, ‖H a b‖ ≤ 1
  mul : ∀ a d x, IsCoprime a s → Squarefree (d*x) → IsCoprime (d*x) s →
    H a (d*x) = H a d * H a x

variable {s : Ideal (𝓞 k)} {H : Ideal (𝓞 k) → Ideal (𝓞 k) → ℂ}

def shell (s : 𝓘) (X : ℝ) : Finset 𝓘 := open Classical in
  (sieveIdeals s (2*X)).filter fun a => X < (absNorm a : ℝ)

lemma mem_cutoff {X : ℝ} (hX : 0 ≤ X) {a : 𝓘} :
    a ∈ sieveIdeals s X ↔ (absNorm a : ℝ) ≤ X ∧ Squarefree a ∧ IsCoprime a s := by
  simp only [sieveIdeals, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Nat.le_floor_iff hX]

lemma mem_shell {X : ℝ} (hX : 0 ≤ X) {a : 𝓘} :
    a ∈ shell s X ↔ X < (absNorm a : ℝ) ∧ (absNorm a : ℝ) ≤ 2*X ∧ Squarefree a ∧ IsCoprime a s := by
  rw [shell, mem_filter, mem_cutoff (by positivity), and_comm]

variable (k) in
open Classical in
/-- The dyadic divisor block `D ≤ N d < 2 D`. -/
def divisorBlock (D : ℝ) : Finset (𝓘) :=
  (idealsLe k (2 * D)).filter fun d => D ≤ (absNorm d : ℝ) ∧ (absNorm d : ℝ) < 2 * D

open Classical in
/-- Möbius detection of coprimality for the pair sum with the divisor restrictions
`d₁ ∣ b`, `d₂ ∣ c`. -/
theorem sum_coprime_dvd_dvd_eq (S T : Finset (𝓘)) (hS : ∀ b ∈ S, Squarefree b)
    (hT : ∀ b ∈ S, ∀ r, r ∣ b → r ∈ T) (d₁ d₂ : 𝓘) (x y : 𝓘 → ℂ) :
    ∑ p ∈ (S ×ˢ S).filter (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2),
        x p.1 * y p.2 =
      ∑ r ∈ T, mu r * ((∑ b ∈ S.filter (fun b => d₁ ∣ b ∧ r ∣ b), x b) *
        ∑ c ∈ S.filter (fun c => d₂ ∣ c ∧ r ∣ c), y c) := by
  set x' : 𝓘 → ℂ := fun b => if d₁ ∣ b then x b else 0 with hx'
  set y' : 𝓘 → ℂ := fun b => if d₂ ∣ b then y b else 0 with hy'
  have hx : ∀ r, ∑ b ∈ S.filter (fun b => d₁ ∣ b ∧ r ∣ b), x b =
      ∑ b ∈ S.filter (r ∣ ·), x' b := by
    intro r
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [x']
    by_cases h1 : d₁ ∣ b <;> by_cases h2 : r ∣ b <;> simp [h1, h2]
  have hy : ∀ r, ∑ b ∈ S.filter (fun b => d₂ ∣ b ∧ r ∣ b), y b =
      ∑ b ∈ S.filter (r ∣ ·), y' b := by
    intro r
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [y']
    by_cases h1 : d₂ ∣ b <;> by_cases h2 : r ∣ b <;> simp [h1, h2]
  have hl : ∑ p ∈ (S ×ˢ S).filter (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2),
        x p.1 * y p.2 =
      ∑ p ∈ (S ×ˢ S).filter (fun p => IsCoprime p.1 p.2), x' p.1 * y' p.2 := by
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp only [x', y']
    by_cases h1 : IsCoprime p.1 p.2 <;> by_cases h2 : d₁ ∣ p.1 <;> by_cases h3 : d₂ ∣ p.2 <;>
      simp [h1, h2, h3]
  rw [hl]
  simp only [hx, hy]
  have h1 : ∀ p ∈ S ×ˢ S, (if IsCoprime p.1 p.2 then x' p.1 * y' p.2 else 0) =
      ∑ r ∈ T, (if r ∣ p.1 ∧ r ∣ p.2 then mu r * (x' p.1 * y' p.2) else 0) := by
    intro p hp
    rw [Finset.mem_product] at hp
    have := sum_mu_dvd_dvd (hS p.2 hp.2) (T := T) (hT p.2 hp.2) (b := p.1)
    calc _ = (if IsCoprime p.1 p.2 then (1 : ℂ) else 0) * (x' p.1 * y' p.2) := by
          split_ifs <;> simp
      _ = _ := by
          rw [← this, Finset.sum_mul]
          refine Finset.sum_congr rfl fun r _ => ?_
          split_ifs <;> simp
  rw [Finset.sum_filter, Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_mul_sum, Finset.sum_product]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  by_cases h1 : r ∣ b <;> by_cases h2 : r ∣ c <;> simp [h1, h2]

open Classical in
lemma sum_filter_dvd_reindex {M : Type*} [AddCommMonoid M] {P D : ℝ} (hP : 0 ≤ P)
    (hD : 1 ≤ D) {d : 𝓘} (hdD : D ≤ absNorm d) (r : 𝓘) (f : 𝓘 → M) :
    ∑ b ∈ (shell s P).filter (fun b => d ∣ b ∧ r ∣ b), f b =
      ∑ x ∈ sieveIdeals s (2 * P / D),
        if d * x ∈ shell s P ∧ r ∣ d * x then f (d * x) else 0 := by
  have hd : d ≠ ⊥ := by
    rintro rfl
    simp at hdD
    linarith
  have hD0 : (0 : ℝ) < D := by linarith
  have hdpos : (0 : ℝ) < absNorm d := lt_of_lt_of_le hD0 hdD
  rw [← Finset.sum_filter, ← Finset.sum_image (g := (d * ·))
    (fun x _ y _ h => mul_left_cancel₀ hd h)]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨hb, ⟨x, rfl⟩, hr⟩
    refine ⟨x, ⟨?_, hb, hr⟩, rfl⟩
    obtain ⟨h1, h2, h3, h4⟩ := (mem_shell hP).mp hb
    rw [mem_cutoff (by positivity)]
    refine ⟨?_, h3.squarefree_of_dvd (dvd_mul_left _ _),
      h4.of_isCoprime_of_dvd_left (dvd_mul_left _ _)⟩
    rw [le_div_iff₀ hD0]
    rw [map_mul, Nat.cast_mul] at h2
    have : (0 : ℝ) ≤ absNorm x := Nat.cast_nonneg _
    nlinarith
  · rintro ⟨x, ⟨-, hb, hr⟩, rfl⟩
    exact ⟨hb, dvd_mul_right _ _, hr⟩

open Classical in
lemma sum_norm_sq_le_block {Lb B P D : ℝ} (hP : 0 ≤ P) (hD : 1 ≤ D)
    (hH : MultiplicativeEntries s H) (hLb : SieveBound (sieveIdeals s (2 * B)) (sieveIdeals s (2 * P / D))
      H Lb) {rows : Finset (𝓘)}
    (hrows : rows ⊆ sieveIdeals s (2 * B)) {d : 𝓘} (hdD : D ≤ absNorm d)
    (r : 𝓘) (v : 𝓘 → ℂ) :
    ∑ a ∈ rows, ‖∑ b ∈ (shell s P).filter (fun b => d ∣ b ∧ r ∣ b), v b * H a b‖ ^ 2 ≤
      Lb * ∑ b ∈ (shell s P).filter (fun b => d ∣ b ∧ r ∣ b), ‖v b‖ ^ 2 := by
  set cols := sieveIdeals s (2 * P / D)
  set z : 𝓘 → ℂ := fun x => if d * x ∈ shell s P ∧ r ∣ d * x then v (d * x) else 0
    with hz
  have h1 : ∀ a ∈ rows, ‖∑ b ∈ (shell s P).filter (fun b => d ∣ b ∧ r ∣ b),
      v b * H a b‖ ≤ ‖∑ x ∈ cols, z x * H a x‖ := by
    intro a ha
    rw [sum_filter_dvd_reindex hP hD hdD r (fun b => v b * H a b)]
    have : ∑ x ∈ cols, (if d * x ∈ shell s P ∧ r ∣ d * x then v (d * x) * H a (d * x)
        else 0) = H a d * ∑ x ∈ cols, z x * H a x := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases h : d * x ∈ shell s P ∧ r ∣ d * x
      · have hst := (mem_shell hP).mp h.1
        have hm := hH.mul a d x ((mem_filter.mp (hrows ha)).2.2) hst.2.2.1 hst.2.2.2
        simp only [h, and_self, ite_true, hz, hm]
        ring
      · simp [h, hz]
    rw [this, norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (hH.norm_le a d)
  have h2 : ∑ b ∈ (shell s P).filter (fun b => d ∣ b ∧ r ∣ b), ‖v b‖ ^ 2 =
      ∑ x ∈ cols, ‖z x‖ ^ 2 := by
    rw [sum_filter_dvd_reindex hP hD hdD r (fun b => ‖v b‖ ^ 2)]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases h : d * x ∈ shell s P ∧ r ∣ d * x <;> simp [h, hz]
  rw [h2]
  refine le_trans (Finset.sum_le_sum fun a ha => ?_) ((hLb.restrict hrows subset_rfl) z)
  exact pow_le_pow_left₀ (norm_nonneg _) (h1 a ha) 2

open Classical in
omit [NumberField k] in
private lemma sum_dvd_pair {Δ T : Finset (𝓘)} (b : 𝓘) (c : ℝ) :
    ∑ d ∈ Δ, ∑ r ∈ T, (if d ∣ b ∧ r ∣ b then c else 0) =
      ((Δ.filter (· ∣ b)).card : ℝ) * (T.filter (· ∣ b)).card * c := by
  rw [Finset.card_filter, Finset.card_filter]
  push_cast
  rw [Finset.sum_mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  by_cases h1 : d ∣ b <;> by_cases h2 : r ∣ b <;> simp [h1, h2]

open Classical in
lemma sum_sum_filter_le (Δ T S : Finset (𝓘)) (hS : ∀ b ∈ S, b ≠ ⊥)
    (f : 𝓘 → ℝ) (hf : ∀ b, 0 ≤ f b) :
    ∑ d ∈ Δ, ∑ r ∈ T, ∑ b ∈ S.filter (fun b => d ∣ b ∧ r ∣ b), f b ≤
      ∑ b ∈ S, ((idealDivisors b).card : ℝ) ^ 2 * f b := by
  simp only [Finset.sum_filter]
  rw [Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun r _ => rfl,
    Finset.sum_congr rfl fun d _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [sum_dvd_pair]
  have h1 : ((Δ.filter (· ∣ b)).card : ℝ) ≤ (idealDivisors b).card := by
    refine Nat.cast_le.mpr (Finset.card_le_card fun d hd => ?_)
    exact (mem_idealDivisors (hS b hb)).mpr (Finset.mem_filter.mp hd).2
  have h2 : ((T.filter (· ∣ b)).card : ℝ) ≤ (idealDivisors b).card := by
    refine Nat.cast_le.mpr (Finset.card_le_card fun d hd => ?_)
    exact (mem_idealDivisors (hS b hb)).mpr (Finset.mem_filter.mp hd).2
  have := mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  rw [← sq] at this
  exact mul_le_mul_of_nonneg_right this (hf b)


open Classical in
/-- The row mean square on a dyadic divisor block, with the two divisor choices counted
for each original column. The reduced column cutoff is 2P/D. -/
theorem divisorMeanSquare (hH : MultiplicativeEntries s H) {B P D L : ℝ}
    (hP : 0 ≤ P) (hD : 1 ≤ D) (hL : 0 ≤ L)
    (bound : SieveBound (sieveIdeals s (2*B)) (sieveIdeals s (2*P/D)) H L)
    {rows : Finset 𝓘} (hr : rows ⊆ sieveIdeals s (2*B)) (T : Finset 𝓘) (v : 𝓘 → ℂ) :
    ∑ a ∈ rows, ∑ d ∈ divisorBlock k D, ∑ r ∈ T,
      ‖∑ b ∈ (shell s P).filter (fun b => d ∣ b ∧ r ∣ b), v b * H a b‖^2 ≤
    L * ∑ b ∈ shell s P, ((idealDivisors b).card : ℝ)^2 * ‖v b‖^2 := by
  classical
  rw [sum_comm]
  calc _ = ∑ d ∈ divisorBlock k D, ∑ r ∈ T, ∑ a ∈ rows,
          ‖∑ b ∈ (shell s P).filter (fun b => d ∣ b ∧ r ∣ b), v b * H a b‖^2 :=
            sum_congr rfl fun d _ => sum_comm
       _ ≤ ∑ d ∈ divisorBlock k D, ∑ r ∈ T,
          L * ∑ b ∈ (shell s P).filter (fun b => d ∣ b ∧ r ∣ b), ‖v b‖^2 :=
            sum_le_sum fun d hd => sum_le_sum fun r _ =>
              sum_norm_sq_le_block hP hD hH bound hr (mem_filter.mp hd).2.1 r v
       _ ≤ _ := by
         simp only [← mul_sum]
         exact mul_le_mul_of_nonneg_left (sum_sum_filter_le _ _ _ (fun b hb => ((mem_shell hP).mp hb).2.2.1.ne_zero)
           (fun b => ‖v b‖^2) (fun _ => by positivity)) hL

private lemma sum4_mul_le {ι₁ ι₂ ι₃ ι₄ : Type*} (s₁ : Finset ι₁) (s₂ : Finset ι₂)
    (s₃ : Finset ι₃) (s₄ : Finset ι₄) (f g : ι₁ → ι₂ → ι₃ → ι₄ → ℝ) :
    ∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, f a b c d * g a b c d ≤
      √(∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, f a b c d ^ 2) *
        √(∑ a ∈ s₁, ∑ b ∈ s₂, ∑ c ∈ s₃, ∑ d ∈ s₄, g a b c d ^ 2) := by
  have := Real.sum_mul_le_sqrt_mul_sqrt (s₁ ×ˢ s₂ ×ˢ s₃ ×ˢ s₄)
    (fun q => f q.1 q.2.1 q.2.2.1 q.2.2.2) (fun q => g q.1 q.2.1 q.2.2.1 q.2.2.2)
  simpa only [Finset.sum_product] using this

lemma card_divisorBlock_le {K D : ℝ} (hK : ∀ x : ℝ, 1 ≤ x → ((idealsLe k x).card : ℝ) ≤ K * x)
    (hD : 1 ≤ D) : ((divisorBlock k D).card : ℝ) ≤ max K 0 * (2 * D) := by
  classical
  have h1 : (divisorBlock k D).card ≤ (idealsLe k (2 * D)).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  calc _ ≤ ((idealsLe k (2 * D)).card : ℝ) := Nat.cast_le.mpr h1
    _ ≤ K * (2 * D) := hK _ (by linarith)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)


open Classical in
/-- One pair of dyadic divisor blocks in [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4"). T bounds the divisor count of an
original column. A joint restriction on the two divisors may be dropped after
absolute values, so the estimate applies to each of the five divisor ranges. -/
theorem divisorSeparation (hH : MultiplicativeEntries s H)
    {C : ℝ} (hC : 0 ≤ C) (hcount : ∀ x : ℝ, 1 ≤ x → ((idealsLe k x).card : ℝ) ≤ C*x)
    {B P D₁ D₂ L₁ L₂ T₀ : ℝ} (hP : 0 ≤ P) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hL₁0 : 0 ≤ L₁) (hL₂0 : 0 ≤ L₂)
    (hL₁ : SieveBound (sieveIdeals s (2*B)) (sieveIdeals s (2*P/D₁)) H L₁)
    (hL₂ : SieveBound (sieveIdeals s (2*B)) (sieveIdeals s (2*P/D₂)) H L₂)
    {rows : Finset 𝓘} (hrows : rows ⊆ sieveIdeals s (2*B))
    (hT₀ : ∀ b ∈ shell s P, ((idealDivisors b).card : ℝ) ≤ T₀) (v v' : 𝓘 → ℂ) :
    ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock k D₁, ∑ d₂ ∈ divisorBlock k D₂,
      ‖∑ p ∈ (shell s P ×ˢ shell s P).filter
          (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2),
          v p.1 * v' p.2 * (H a p.1 * H a p.2)‖ ≤
      (2*C*T₀^2) * √(D₁*D₂) * √(L₁*L₂) *
        √(∑ b ∈ shell s P, ‖v b‖^2) * √(∑ b ∈ shell s P, ‖v' b‖^2) := by
  set S := shell s P with hSdef
  set T := idealsLe k (2*P) with hTdef
  have hS : ∀ b ∈ S, Squarefree b := fun _ hb => ((mem_shell hP).mp hb).2.2.1
  have hT : ∀ b ∈ S, ∀ r, r ∣ b → r ∈ T := by
    intro b hb r hr
    rw [hTdef, mem_idealsLe (by positivity)]
    apply le_trans _ ((mem_shell hP).mp hb).2.1
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr (hS _ hb).ne_zero))
      (map_dvd absNorm hr)
  set X : 𝓘 → 𝓘 → 𝓘 → ℂ := fun a d r =>
    ∑ b ∈ S.filter (fun b => d ∣ b ∧ r ∣ b), v b * H a b with hX
  set Y : 𝓘 → 𝓘 → 𝓘 → ℂ := fun a d r =>
    ∑ b ∈ S.filter (fun b => d ∣ b ∧ r ∣ b), v' b * H a b with hY
  have step1 : ∀ a d₁ d₂, ‖∑ p ∈ (S ×ˢ S).filter
            (fun p => IsCoprime p.1 p.2 ∧ d₁ ∣ p.1 ∧ d₂ ∣ p.2),
          v p.1 * v' p.2 * (H a p.1 * H a p.2)‖ ≤
        ∑ r ∈ T, ‖X a d₁ r‖ * ‖Y a d₂ r‖ := by
    intro a d₁ d₂
    have := sum_coprime_dvd_dvd_eq S T hS hT d₁ d₂ (fun b => v b * H a b)
      (fun c => v' c * H a c)
    rw [Finset.sum_congr rfl fun p _ => (by ring : v p.1 * v' p.2 *
      (H a p.1 * H a p.2) = (v p.1 * H a p.1) *
        (v' p.2 * H a p.2)), this]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
    rw [norm_mul, norm_mul]
    exact mul_le_of_le_one_left (by positivity) (norm_mu_le r)
  have step2 := (Finset.sum_le_sum fun a (_ : a ∈ rows) => Finset.sum_le_sum fun d₁ (_ :
    d₁ ∈ divisorBlock k D₁) => Finset.sum_le_sum fun d₂ (_ : d₂ ∈ divisorBlock k D₂) =>
      step1 a d₁ d₂).trans
    (sum4_mul_le rows (divisorBlock k D₁) (divisorBlock k D₂) T
      (fun a d₁ d₂ r => ‖X a d₁ r‖) (fun a d₁ d₂ r => ‖Y a d₂ r‖))
  set V := ∑ b ∈ S, ‖v b‖ ^ 2 with hV
  set V' := ∑ b ∈ S, ‖v' b‖ ^ 2 with hV'
  have hV0 : 0 ≤ V := Finset.sum_nonneg fun _ _ => by positivity
  have hV'0 : 0 ≤ V' := Finset.sum_nonneg fun _ _ => by positivity

  have moment {D L : ℝ} (hD : 1 ≤ D) (hL0 : 0 ≤ L)
      (hL : SieveBound (sieveIdeals s (2*B)) (sieveIdeals s (2*P/D)) H L) (w : 𝓘 → ℂ) :
      ∑ a ∈ rows, ∑ d ∈ divisorBlock k D, ∑ r ∈ T,
        ‖∑ b ∈ S.filter (fun b => d ∣ b ∧ r ∣ b), w b * H a b‖^2 ≤
        T₀^2 * L * ∑ b ∈ S, ‖w b‖^2 := by
    refine (divisorMeanSquare hH hP hD hL0 hL hrows T w).trans ?_
    rw [mul_comm (T₀^2) L, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hL0
    rw [mul_sum]
    exact sum_le_sum fun b hb => by
      gcongr
      exact hT₀ b hb
  have hA := moment hD₁ hL₁0 hL₁ v
  have hB' := moment hD₂ hL₂0 hL₂ v'
  have hc₁ := card_divisorBlock_le hcount hD₁
  have hc₂ := card_divisorBlock_le hcount hD₂
  rw [max_eq_left hC] at hc₁ hc₂
  have hA0 : 0 ≤ ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock k D₁, ∑ r ∈ T, ‖X a d₁ r‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      positivity
  have hB0 : 0 ≤ ∑ a ∈ rows, ∑ d₂ ∈ divisorBlock k D₂, ∑ r ∈ T, ‖Y a d₂ r‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
      positivity
  have hXsum : ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock k D₁, ∑ d₂ ∈ divisorBlock k D₂, ∑ r ∈ T,
      ‖X a d₁ r‖ ^ 2 ≤ (2 * C * D₂) * (T₀^2 * L₁ * V) := by
    have : ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock k D₁, ∑ d₂ ∈ divisorBlock k D₂, ∑ r ∈ T,
        ‖X a d₁ r‖ ^ 2 = ((divisorBlock k D₂).card : ℝ) *
          ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock k D₁, ∑ r ∈ T, ‖X a d₁ r‖ ^ 2 := by
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [this]
    calc _ ≤ (C * (2 * D₂)) * (T₀^2 * L₁ * V) :=
          mul_le_mul hc₂ hA hA0 (by positivity)
      _ = _ := by ring
  have hYsum : ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock k D₁, ∑ d₂ ∈ divisorBlock k D₂, ∑ r ∈ T,
      ‖Y a d₂ r‖ ^ 2 ≤ (2 * C * D₁) * (T₀^2 * L₂ * V') := by
    have : ∑ a ∈ rows, ∑ d₁ ∈ divisorBlock k D₁, ∑ d₂ ∈ divisorBlock k D₂, ∑ r ∈ T,
        ‖Y a d₂ r‖ ^ 2 = ((divisorBlock k D₁).card : ℝ) *
          ∑ a ∈ rows, ∑ d₂ ∈ divisorBlock k D₂, ∑ r ∈ T, ‖Y a d₂ r‖ ^ 2 := by
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_comm]
      simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
    rw [this]
    calc _ ≤ (C * (2 * D₁)) * (T₀^2 * L₂ * V') :=
          mul_le_mul hc₁ hB' hB0 (by positivity)
      _ = _ := by ring
  have hD₁0 : (0 : ℝ) ≤ D₁ := by linarith
  have hD₂0 : (0 : ℝ) ≤ D₂ := by linarith
  refine step2.trans ?_
  refine (mul_le_mul (Real.sqrt_le_sqrt hXsum) (Real.sqrt_le_sqrt hYsum) (Real.sqrt_nonneg _)
    (Real.sqrt_nonneg _)).trans_eq ?_
  rw [← Real.sqrt_mul (by positivity)]
  have e : (2 * C * D₂) * (T₀^2 * L₁ * V) * ((2 * C * D₁) * (T₀^2 * L₂ * V')) =
      (2 * C * T₀^2) ^ 2 * (D₁ * D₂) * (L₁ * L₂) * V * V' := by ring
  rw [e, Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * C * T₀^2) ^ 2 * (D₁ * D₂) * (L₁ * L₂) * V),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * C * T₀^2) ^ 2 * (D₁ * D₂) * (L₁ * L₂)),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * C * T₀^2) ^ 2 * (D₁ * D₂)),
    Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 * C * T₀^2) ^ 2), Real.sqrt_sq (by positivity)]



end Masullo.QRH.MeanSquare.General
