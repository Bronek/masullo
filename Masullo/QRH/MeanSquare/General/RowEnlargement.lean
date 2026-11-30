import Masullo.QRH.MeanSquare.General.Iteration

/-! # Row enlargement by averaging over good prime ideals -/

noncomputable section

open NumberField Ideal Filter

namespace Masullo.QRH.MeanSquare.General

variable {K : Type} [Field K] [NumberField K]
local notation "𝓘" => Ideal (𝓞 K)
variable {s : Ideal (𝓞 K)} {χ : Ideal (𝓞 K) → (Ideal (𝓞 K) →*₀ ℂ)}

private abbrev entry (χ : 𝓘 → (𝓘 →*₀ ℂ)) (a b : 𝓘) := χ b a

/-- Fixed-field short-interval consequence of J.-P. Serre, *Lectures on N_X(p)*,
Taiwan lectures (2011), §3.1.2, Theorem 3.1, p. 24. Subtract the counts at
`4y/3` and `y` and delete the finitely many primes of the nonzero modulus. -/
def ShortIntervalPrimes (s : 𝓘) : Prop :=
  ∃ T₀ : ℝ, ∀ y : ℝ, T₀ ≤ y → ∃ Ps : Finset 𝓘,
    (∀ P ∈ Ps, P.IsMaximal ∧ P ≠ ⊥ ∧ IsCoprime P s ∧ y < absNorm P ∧
      (absNorm P : ℝ) ≤ 4 / 3 * y) ∧ y / (14 * Real.log y) ≤ Ps.card

/-! ### Prime factors of large norm -/

open Classical in
/-- The distinct prime factors of norm at least `y` of a nonzero ideal `n` from a finite set
have product of norms at most `N(n)`. -/
private lemma pow_card_filter_dvd_le {Ps : Finset 𝓘} (hprime : ∀ P ∈ Ps, Prime P)
    {y : ℝ} (hy : 0 ≤ y) (hnorm : ∀ P ∈ Ps, y ≤ absNorm P) {n : 𝓘} (hn : n ≠ ⊥) :
    y ^ (Ps.filter (· ∣ n)).card ≤ absNorm n := by
  classical
  set S := Ps.filter (· ∣ n)
  have hdvd : ∏ P ∈ S, P ∣ n := Finset.prod_primes_dvd n
    (fun P hP => hprime P (Finset.mem_filter.1 hP).1) (fun P hP => (Finset.mem_filter.1 hP).2)
  have hle : absNorm (∏ P ∈ S, P) ≤ absNorm n :=
    Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.2 hn)) (map_dvd absNorm hdvd)
  rw [map_prod] at hle
  calc y ^ S.card = ∏ P ∈ S, y := (Finset.prod_const y).symm
    _ ≤ ∏ P ∈ S, (absNorm P : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ => hy) fun P hP => hnorm P (Finset.mem_filter.1 hP).1
    _ ≤ absNorm n := by exact_mod_cast hle

/-! ### The least bound -/

/-- A finite matrix with entries of norm at most one has a least nonnegative bound. -/
private lemma exists_least_bound {ι κ : Type*} {rows : Finset ι} {cols : Finset κ}
    {H : ι → κ → ℂ} (hH : ∀ a b, ‖H a b‖ ≤ 1) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ SieveBound rows cols H B₁ ∧
      ∀ β : ℝ, 0 ≤ β → SieveBound rows cols H β → B₁ ≤ β := by
  set S := {β : ℝ | 0 ≤ β ∧ SieveBound rows cols H β}
  have hne : S.Nonempty := ⟨_, by positivity, SieveBound.of_norm_le_one hH⟩
  have hbdd : BddBelow S := ⟨0, fun β hβ => hβ.1⟩
  refine ⟨sInf S, le_csInf hne fun β hβ => hβ.1, fun z => ?_,
    fun β hβ hb => csInf_le hbdd ⟨hβ, hb⟩⟩
  have hG : 0 ≤ ∑ b ∈ cols, ‖z b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hG.eq_or_lt with h0 | hpos
  · obtain ⟨β, hβ⟩ := hne
    calc _ ≤ β * ∑ b ∈ cols, ‖z b‖ ^ 2 := hβ.2 z
      _ = _ := by rw [← h0]; ring
  · exact (div_le_iff₀ hpos).1 (le_csInf hne fun β hβ => (div_le_iff₀ hpos).2 (hβ.2 z))

/-! ### One prime -/

private lemma norm_add_sq_le' (x y : ℂ) : ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  nlinarith [norm_nonneg (x + y), norm_nonneg x, norm_nonneg y, sq_nonneg (‖x‖ - ‖y‖)]

open Classical in
/-- Heath-Brown, §3, Lemma 9, for one prime `P`: the rows prime to `P` move to the rows `P a`,
the columns divisible by `P` cost `B₁`, and the rows divisible by `P` keep their energy. -/
private lemma rowEnergy_le_of_prime (hnorm : ∀ a b, ‖entry χ a b‖ ≤ 1) {H R R' cols : Finset 𝓘} {B B₁ : ℝ} (hB0 : 0 ≤ B)
    (hB : SieveBound R' cols (entry χ) B) (hB₁ : SieveBound R cols (entry χ) B₁)
    (hHR : H ⊆ R) {P : 𝓘} (hP0 : P ≠ 0) (hmap : ∀ a ∈ H, ¬ P ∣ a → P * a ∈ R')
    (hzero : ∀ b ∈ cols, P ∣ b → entry χ P b = 0)
    (hsq : ∀ b ∈ cols, ¬ P ∣ b → entry χ P b ^ 2 = 1) (z : 𝓘 → ℂ) :
    ∑ a ∈ H, ‖∑ b ∈ cols, z b * entry χ a b‖ ^ 2 ≤
      2 * B * ∑ b ∈ cols, ‖z b‖ ^ 2 + 2 * B₁ * ∑ b ∈ cols with P ∣ b, ‖z b‖ ^ 2 +
        ∑ a ∈ H with P ∣ a, ‖∑ b ∈ cols, z b * entry χ a b‖ ^ 2 := by
  classical
  set w : 𝓘 → ℂ := fun b => z b * entry χ P b
  set v : 𝓘 → ℂ := fun b => if P ∣ b then z b else 0
  have hsplit (a : 𝓘) : ∑ b ∈ cols, z b * entry χ a b =
      ∑ b ∈ cols, w b * entry χ (P * a) b + ∑ b ∈ cols, v b * entry χ a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b hb => ?_
    have h0 := hzero b hb
    have h1 := hsq b hb
    simp only [w, v, entry, map_mul] at h0 h1 ⊢
    by_cases h : P ∣ b
    · simp [h, h0 h]
    · simp only [h, ite_false, zero_mul, add_zero]
      linear_combination (-(z b * χ b a)) * h1 h
  have hw : ∑ b ∈ cols, ‖w b‖ ^ 2 ≤ ∑ b ∈ cols, ‖z b‖ ^ 2 := by
    refine Finset.sum_le_sum fun b _ => ?_
    simp only [w, norm_mul]
    gcongr
    exact mul_le_of_le_one_right (norm_nonneg _) (hnorm _ _)
  have hv : ∑ b ∈ cols, ‖v b‖ ^ 2 = ∑ b ∈ cols with P ∣ b, ‖z b‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [v]
    split_ifs <;> simp
  set Hc := H.filter (¬ P ∣ ·)
  have himage : Hc.image (P * ·) ⊆ R' := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact hmap a (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 ha).2
  have hgood : ∑ a ∈ Hc, ‖∑ b ∈ cols, z b * entry χ a b‖ ^ 2 ≤
      2 * B * ∑ b ∈ cols, ‖z b‖ ^ 2 + 2 * B₁ * ∑ b ∈ cols with P ∣ b, ‖z b‖ ^ 2 := by
    calc _ ≤ ∑ a ∈ Hc, (2 * ‖∑ b ∈ cols, w b * entry χ (P * a) b‖ ^ 2 +
          2 * ‖∑ b ∈ cols, v b * entry χ a b‖ ^ 2) :=
          Finset.sum_le_sum fun a _ => by rw [hsplit a]; exact norm_add_sq_le' _ _
      _ = 2 * ∑ x ∈ Hc.image (P * ·), ‖∑ b ∈ cols, w b * entry χ x b‖ ^ 2 +
          2 * ∑ a ∈ Hc, ‖∑ b ∈ cols, v b * entry χ a b‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
            Finset.sum_image fun x _ y _ hxy => mul_left_cancel₀ hP0 hxy]
      _ ≤ 2 * (B * ∑ b ∈ cols, ‖w b‖ ^ 2) + 2 * (B₁ * ∑ b ∈ cols, ‖v b‖ ^ 2) := by
          gcongr
          · exact (Finset.sum_le_sum_of_subset_of_nonneg himage
              fun _ _ _ => sq_nonneg _).trans (hB w)
          · exact (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans hHR)
              fun _ _ _ => sq_nonneg _).trans (hB₁ v)
      _ ≤ _ := by
          rw [hv]
          nlinarith [mul_le_mul_of_nonneg_left hw hB0]
  rw [← Finset.sum_filter_add_sum_filter_not H (P ∣ ·)]
  linarith

/-! ### Averaging over the primes -/

/-- Double counting: if every `b ∈ s` is related to at most `k` elements of `Ps`, the sum over
`P ∈ Ps` of the sums over the `b` related to `P` is at most `k` times the sum over `s`. -/
private lemma sum_paired_subsets_le {α β : Type*} (Ps : Finset α) (s : Finset β)
    (r : α → β → Prop) [∀ P b, Decidable (r P b)] {k : ℝ}
    (hk : ∀ b ∈ s, ((Ps.filter (r · b)).card : ℝ) ≤ k) {f : β → ℝ} (hf : ∀ b ∈ s, 0 ≤ f b) :
    ∑ P ∈ Ps, ∑ b ∈ s with r P b, f b ≤ k * ∑ b ∈ s, f b := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun b hb => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hk b hb) (hf b hb)

open Classical in
/-- Averaging the bound of `rowEnergy_le_of_prime` over a set `Ps` of primes, each row and column
being divisible by at most `k ≤ #Ps / 12` of them, gives `2B + B₁/4` for the rows `H`. -/
private lemma sieveBound_half (hnorm : ∀ a b, ‖entry χ a b‖ ≤ 1) {H R R' cols : Finset 𝓘} {B B₁ k : ℝ} (hB0 : 0 ≤ B)
    (hB₁0 : 0 ≤ B₁) (hB : SieveBound R' cols (entry χ) B)
    (hB₁ : SieveBound R cols (entry χ) B₁) (hHR : H ⊆ R) (Ps : Finset 𝓘)
    (hpos : 0 < Ps.card) (hk0 : 0 ≤ k) (hk : 12 * k ≤ Ps.card)
    (hP : ∀ P ∈ Ps, P ≠ 0 ∧ (∀ a ∈ H, ¬ P ∣ a → P * a ∈ R') ∧
      (∀ b ∈ cols, P ∣ b → entry χ P b = 0) ∧
      (∀ b ∈ cols, ¬ P ∣ b → entry χ P b ^ 2 = 1))
    (hrow : ∀ a ∈ H, ((Ps.filter (· ∣ a)).card : ℝ) ≤ k)
    (hcol : ∀ b ∈ cols, ((Ps.filter (· ∣ b)).card : ℝ) ≤ k) :
    SieveBound H cols (entry χ) (2 * B + B₁ / 4) := by
  classical
  intro z
  set S := ∑ a ∈ H, ‖∑ b ∈ cols, z b * entry χ a b‖ ^ 2
  set Z := ∑ b ∈ cols, ‖z b‖ ^ 2
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hsum : (Ps.card : ℝ) * S ≤ Ps.card * (2 * B * Z) +
      2 * B₁ * ∑ P ∈ Ps, ∑ b ∈ cols with P ∣ b, ‖z b‖ ^ 2 +
      ∑ P ∈ Ps, ∑ a ∈ H with P ∣ a, ‖∑ b ∈ cols, z b * entry χ a b‖ ^ 2 := by
    calc (Ps.card : ℝ) * S = ∑ P ∈ Ps, S := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ Ps, (2 * B * Z + 2 * B₁ * ∑ b ∈ cols with P ∣ b, ‖z b‖ ^ 2 +
          ∑ a ∈ H with P ∣ a, ‖∑ b ∈ cols, z b * entry χ a b‖ ^ 2) := by
          refine Finset.sum_le_sum fun P hP' => ?_
          obtain ⟨h0, hmap, hzero, hsq⟩ := hP P hP'
          exact rowEnergy_le_of_prime hnorm hB0 hB hB₁ hHR h0 hmap hzero hsq z
      _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
            ← Finset.mul_sum]
  have hc := sum_paired_subsets_le Ps cols (fun P b => P ∣ b) hcol
    (f := fun b => ‖z b‖ ^ 2) fun _ _ => sq_nonneg _
  have hr := sum_paired_subsets_le Ps H (fun P a => P ∣ a) hrow
    (f := fun a => ‖∑ b ∈ cols, z b * entry χ a b‖ ^ 2) fun _ _ => sq_nonneg _
  have hSR : S ≤ B₁ * Z := hB₁.restrict hHR subset_rfl z
  have h1 := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ 2 * B₁)
  have h2 := mul_le_mul_of_nonneg_left hSR hk0
  have h3 := mul_le_mul_of_nonneg_right hk (mul_nonneg hB₁0 hZ)
  have hcard : (0 : ℝ) < Ps.card := by exact_mod_cast hpos
  refine le_of_mul_le_mul_left ?_ hcard
  nlinarith

/-- The short-interval prime count implies Heath-Brown row enlargement with factor eight. -/
theorem rowEnlargement_of_primeCount (primeCount : ShortIntervalPrimes s)
    (hnorm : ∀ a b, ‖entry χ a b‖ ≤ 1)
    (primeValues : ∀ P b : 𝓘, Prime P → IsCoprime P s → Squarefree b → IsCoprime b s →
      (P ∣ b → entry χ P b = 0) ∧ (¬P ∣ b → entry χ P b ^ 2 = 1)) :
    RowEnlargement s (entry χ) := by
  classical
  obtain ⟨T₀, hT₀⟩ := primeCount
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨504 + (3 * |T₀| + 3) / Real.log 2, 8,
    add_nonneg (by norm_num) (div_nonneg (by positivity) hl2.le), by norm_num,
    fun X N T B hX hN hT hCT hB0 hB => ?_⟩
  have hXN : 2 ≤ 2 * X * N := by nlinarith
  have hlogXN : Real.log 2 ≤ Real.log (2 * X * N) := Real.log_le_log (by norm_num) hXN
  have hT504 : 504 * Real.log (2 * X * N) ≤ T := by
    have : 0 ≤ (3 * |T₀| + 3) / Real.log 2 * Real.log (2 * X * N) :=
      mul_nonneg (div_nonneg (by positivity) hl2.le) (hl2.le.trans hlogXN)
    nlinarith
  have hTbig : 3 * |T₀| + 3 ≤ T := by
    have h := mul_le_mul_of_nonneg_left hlogXN
      (by positivity : (0 : ℝ) ≤ (3 * |T₀| + 3) / Real.log 2)
    rw [div_mul_cancel₀ _ hl2.ne'] at h
    nlinarith
  have hT₀abs := le_abs_self T₀
  have hT3 : 3 ≤ T := by linarith [abs_nonneg T₀]
  obtain ⟨Ps₁, hPs₁, hc₁⟩ := hT₀ T (by linarith)
  obtain ⟨Ps₂, hPs₂, hc₂⟩ := hT₀ (2 / 3 * T) (by linarith)
  obtain ⟨B₁, hB₁0, hB₁, hmin⟩ :=
    exists_least_bound (rows := shell s X) (cols := shell s N) hnorm
  have hlogT : 0 < Real.log T := Real.log_pos (by linarith)
  set k : ℝ := 2 * Real.log (2 * X * N) / Real.log T
  have hk0 : 0 ≤ k := div_nonneg (by linarith) hlogT.le
  have h21 : 12 * k ≤ T / (21 * Real.log T) := by
    rw [le_div_iff₀ (by positivity)]
    simp only [k]
    rw [show 12 * (2 * Real.log (2 * X * N) / Real.log T) * (21 * Real.log T) =
      504 * Real.log (2 * X * N) by field_simp; ring]
    exact hT504
  have hpos21 : 0 < T / (21 * Real.log T) := by positivity
  have hlog23 : Real.log T ≤ 2 * Real.log (2 / 3 * T) := by
    have h : Real.log T ≤ Real.log ((2 / 3 * T) ^ 2) :=
      Real.log_le_log (by positivity) (by nlinarith)
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hc₁' : T / (21 * Real.log T) ≤ Ps₁.card :=
    le_trans (div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)) hc₁
  have hc₂' : T / (21 * Real.log T) ≤ Ps₂.card := by
    refine le_trans ?_ hc₂
    have hl : Real.log (2 / 3 * T) ≤ Real.log T :=
      Real.log_le_log (by positivity) (by linarith)
    have hl0 : 0 < Real.log (2 / 3 * T) := Real.log_pos (by linarith)
    rw [show 2 / 3 * T / (14 * Real.log (2 / 3 * T)) = T / (21 * Real.log (2 / 3 * T)) by
      field_simp; ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
  -- Counting prime factors of norm above `2T/3`.
  have hcount : ∀ Ps : Finset 𝓘, (∀ P ∈ Ps, Prime P ∧ 2 / 3 * T ≤ absNorm P) →
      ∀ n : 𝓘, n ≠ ⊥ → (absNorm n : ℝ) ≤ 2 * X * N →
        ((Ps.filter (· ∣ n)).card : ℝ) ≤ k := by
    intro Ps hPs n hn hnN
    have hpow := (pow_card_filter_dvd_le (fun P hP => (hPs P hP).1) (by positivity)
      (fun P hP => (hPs P hP).2) hn).trans hnN
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow] at hlog
    rw [le_div_iff₀ hlogT]
    nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (Ps.filter (· ∣ n)).card)]
  have hX0 : (0 : ℝ) ≤ X := by linarith
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hshell {Y : ℝ} (hY : 0 ≤ Y) {n : 𝓘} (hn : n ∈ shell s Y) :
      (Squarefree n ∧ IsCoprime n s) ∧ n ≠ ⊥ ∧ Y < absNorm n ∧ (absNorm n : ℝ) ≤ 2 * Y := by
    obtain ⟨h1, h2, h3, h4⟩ := (mem_shell hY).1 hn
    exact ⟨⟨h3,h4⟩, h3.ne_zero, h1, h2⟩
  -- One half of the rows with one set of primes.
  have hhalf : ∀ (Hs Ps : Finset 𝓘), Hs ⊆ shell s X →
      T / (21 * Real.log T) ≤ Ps.card →
      (∀ P ∈ Ps, P.IsMaximal ∧ P ≠ ⊥ ∧ IsCoprime P s ∧ 2 / 3 * T ≤ absNorm P) →
      (∀ P ∈ Ps, ∀ a ∈ Hs, T * X < absNorm P * absNorm a ∧
        (absNorm P : ℝ) * absNorm a ≤ 2 * (T * X)) →
      SieveBound Hs (shell s N) (entry χ) (2 * B + B₁ / 4) := by
    intro Hs Ps hHs hcard hgood hsize
    have hpos : 0 < Ps.card := by exact_mod_cast hpos21.trans_le hcard
    refine sieveBound_half hnorm hB0 hB₁0 hB hB₁ hHs Ps hpos hk0 (h21.trans hcard) (fun P hP => ?_)
      (fun a ha => ?_) (fun b hb => ?_)
    · obtain ⟨hmax, h0, hcop, -⟩ := hgood P hP
      have hpr := Ideal.prime_of_isPrime h0 hmax.isPrime
      refine ⟨hpr.ne_zero, fun a ha hPa' => ?_, fun b hb => ?_, fun b hb => ?_⟩
      · obtain ⟨-, -, hsq, hc⟩ := (mem_shell hX0).1 (hHs ha)
        obtain ⟨hlo, hhi⟩ := hsize P hP a ha
        rw [mem_shell (by positivity), map_mul]
        push_cast
        refine ⟨hlo, hhi, squarefree_mul_iff.2 ⟨(hpr.irreducible.isRelPrime_iff_not_dvd).2 hPa',
          hpr.squarefree, hsq⟩, hcop.mul_left hc⟩
      · exact (primeValues P _ hpr hcop (hshell hN0 hb).1.1 (hshell hN0 hb).1.2).1
      · exact (primeValues P _ hpr hcop (hshell hN0 hb).1.1 (hshell hN0 hb).1.2).2
    · obtain ⟨-, hn, -, hle⟩ := hshell hX0 (hHs ha)
      refine hcount Ps (fun P hP => ?_) a hn (by nlinarith)
      obtain ⟨hmax, h0, hcop, hT'⟩ := hgood P hP
      exact ⟨Ideal.prime_of_isPrime h0 hmax.isPrime, hT'⟩
    · obtain ⟨-, hn, -, hle⟩ := hshell hN0 hb
      refine hcount Ps (fun P hP => ?_) b hn (by nlinarith)
      obtain ⟨hmax, h0, hcop, hT'⟩ := hgood P hP
      exact ⟨Ideal.prime_of_isPrime h0 hmax.isPrime, hT'⟩
  have hsum : SieveBound (shell s X) (shell s N) (entry χ) (4 * B + B₁ / 2) := by
    intro z
    rw [← Finset.sum_filter_add_sum_filter_not (shell s X)
      (fun a => (absNorm a : ℝ) ≤ 3 / 2 * X)]
    have h1 := hhalf ((shell s X).filter fun a => (absNorm a : ℝ) ≤ 3 / 2 * X) Ps₁
      (Finset.filter_subset _ _) hc₁' (fun P hP => by
        obtain ⟨h1, h2, h3, h4, -⟩ := hPs₁ P hP
        exact ⟨h1, h2, h3, by linarith⟩) (fun P hP a ha => by
        obtain ⟨-, -, -, h4, h5⟩ := hPs₁ P hP
        obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
        obtain ⟨-, -, hlo, -⟩ := hshell hX0 ha
        constructor <;> nlinarith) z
    have h2 := hhalf ((shell s X).filter fun a => ¬ (absNorm a : ℝ) ≤ 3 / 2 * X) Ps₂
      (Finset.filter_subset _ _) hc₂' (fun P hP => by
        obtain ⟨h1, h2, h3, h4, -⟩ := hPs₂ P hP
        exact ⟨h1, h2, h3, h4.le⟩) (fun P hP a ha => by
        obtain ⟨-, -, -, h4, h5⟩ := hPs₂ P hP
        obtain ⟨ha, ha'⟩ := Finset.mem_filter.1 ha
        obtain ⟨-, -, -, hhi⟩ := hshell hX0 ha
        push Not at ha'
        constructor <;> nlinarith) z
    have hZ : 0 ≤ ∑ b ∈ shell s N, ‖z b‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    nlinarith
  have := hmin _ (by positivity) hsum
  exact hB₁.mono (by linarith)

end Masullo.QRH.MeanSquare.General
