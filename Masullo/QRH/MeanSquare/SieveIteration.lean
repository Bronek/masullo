import Masullo.QRH.MeanSquare.Family

/-!
# The Goldmakher–Louvel iteration for the Eisenstein family

The bound `EisensteinGoldmakherLouvel` is reduced to three estimates on starred dyadic shells:
the initial estimate `(E₂)` (`ShellExponent 2`), Theorem 4.3 of Goldmakher–Louvel under `(E_α)`
(`TheoremFourThreeStep`), and the row enlargement of Heath-Brown's Lemma 9
(`RowEnlargement`). Together they give `(E_{2-1/α})` from `(E_α)`, hence every `(E_α)` with
`α > 1`, and the full-cutoff bound follows by a dyadic decomposition of both indices.
References are to L. Goldmakher and B. Louvel, *A quadratic large sieve inequality over number
fields*, arXiv:1112.1642v2, §4, and to D. R. Heath-Brown, *A mean value estimate for real
character sums*, Acta Arith. 72 (1995), §3, Lemma 9.
-/

noncomputable section

open NumberField Ideal

namespace Masullo.QRH.MeanSquare

/-! ### Bounds on finite matrices -/

theorem SieveBound.mono {ι κ : Type*} {rows : Finset ι} {cols : Finset κ} {H : ι → κ → ℂ}
    {B B' : ℝ} (h : SieveBound rows cols H B) (hB : B ≤ B') : SieveBound rows cols H B' :=
  fun z => (h z).trans
    (mul_le_mul_of_nonneg_right hB (Finset.sum_nonneg fun _ _ => sq_nonneg _))

/-- A bound on every fibre of a row map into `I` gives `#I` times that bound. -/
theorem SieveBound.of_row_fibres {ι κ τ : Type*} [DecidableEq τ] {rows : Finset ι}
    {cols : Finset κ} {H : ι → κ → ℂ} {B : ℝ} (I : Finset τ) (key : ι → τ)
    (hkey : ∀ a ∈ rows, key a ∈ I)
    (h : ∀ i ∈ I, SieveBound (rows.filter (key · = i)) cols H B) :
    SieveBound rows cols H (I.card * B) := by
  intro z
  rw [← Finset.sum_fiberwise_of_maps_to hkey]
  calc _ ≤ ∑ i ∈ I, B * ∑ b ∈ cols, ‖z b‖ ^ 2 := Finset.sum_le_sum fun i hi => h i hi z
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- A bound on every fibre of a column map into `J` gives `#J` times that bound. -/
theorem SieveBound.of_col_fibres {ι κ τ : Type*} [DecidableEq τ] {rows : Finset ι}
    {cols : Finset κ} {H : ι → κ → ℂ} {B : ℝ} (J : Finset τ) (key : κ → τ)
    (hkey : ∀ b ∈ cols, key b ∈ J)
    (h : ∀ j ∈ J, SieveBound rows (cols.filter (key · = j)) H B) :
    SieveBound rows cols H (J.card * B) := by
  intro z
  have hcs (a : ι) : ‖∑ b ∈ cols, z b * H a b‖ ^ 2 ≤
      J.card * ∑ j ∈ J, ‖∑ b ∈ cols.filter (key · = j), z b * H a b‖ ^ 2 := by
    rw [← Finset.sum_fiberwise_of_maps_to hkey]
    calc _ ≤ (∑ j ∈ J, ‖∑ b ∈ cols.filter (key · = j), z b * H a b‖) ^ 2 := by
          gcongr; exact norm_sum_le _ _
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  calc _ ≤ ∑ a ∈ rows, J.card * ∑ j ∈ J, ‖∑ b ∈ cols.filter (key · = j), z b * H a b‖ ^ 2 :=
        Finset.sum_le_sum fun a _ => hcs a
    _ = J.card * ∑ j ∈ J, ∑ a ∈ rows, ‖∑ b ∈ cols.filter (key · = j), z b * H a b‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ J.card * ∑ j ∈ J, B * ∑ b ∈ cols.filter (key · = j), ‖z b‖ ^ 2 := by
        gcongr with j hj; exact h j hj z
    _ = J.card * B * ∑ b ∈ cols, ‖z b‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hkey]; ring

/-- Entries of norm at most one give the trivial bound `#rows · #cols`. -/
theorem SieveBound.of_norm_le_one {ι κ : Type*} {rows : Finset ι} {cols : Finset κ}
    {H : ι → κ → ℂ} (hH : ∀ a b, ‖H a b‖ ≤ 1) :
    SieveBound rows cols H (rows.card * cols.card) := by
  intro z
  have hrow (a : ι) :
      ‖∑ b ∈ cols, z b * H a b‖ ^ 2 ≤ cols.card * ∑ b ∈ cols, ‖z b‖ ^ 2 := by
    calc _ ≤ (∑ b ∈ cols, ‖z b‖) ^ 2 := by
          gcongr
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
          rw [norm_mul]
          exact mul_le_of_le_one_right (norm_nonneg _) (hH a b)
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  calc _ ≤ ∑ a ∈ rows, cols.card * ∑ b ∈ cols, ‖z b‖ ^ 2 := Finset.sum_le_sum fun a _ => hrow a
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

/-! ### Elementary growth bounds -/

private lemma size_le_log {m : ℕ} (hm : 1 ≤ m) :
    (Nat.size m : ℝ) ≤ 1 + Real.log m / Real.log 2 := by
  have hk : 1 ≤ Nat.size m := Nat.size_pos.mpr hm
  have h2 : (2 : ℝ) ^ (Nat.size m - 1) ≤ m := by
    exact_mod_cast Nat.lt_size.mp (by omega : Nat.size m - 1 < Nat.size m)
  have hlog := Real.log_le_log (by positivity) h2
  rw [Real.log_pow] at hlog
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have : ((Nat.size m - 1 : ℕ) : ℝ) ≤ Real.log m / Real.log 2 := (le_div_iff₀ hl).mpr hlog
  push_cast [Nat.cast_sub hk] at this
  linarith

/-- The number of dyadic indices up to `M` is `O_δ(M^δ)`. -/
private lemma card_dyadic_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M : ℝ, 1 ≤ M → ((Nat.size ⌊M⌋₊ + 1 : ℕ) : ℝ) ≤ K * M ^ δ := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨2 + 1 / (δ * Real.log 2), by positivity, fun M hM => ?_⟩
  have hm : 1 ≤ ⌊M⌋₊ := Nat.le_floor (by simpa using hM)
  have hmM : (⌊M⌋₊ : ℝ) ≤ M := Nat.floor_le (by linarith)
  have hM1 : 1 ≤ M ^ δ := Real.one_le_rpow hM hδ.le
  have hlog : Real.log ⌊M⌋₊ ≤ M ^ δ / δ :=
    (Real.log_le_log (by exact_mod_cast hm) hmM).trans (Real.log_le_rpow_div (by linarith) hδ)
  have hs := size_le_log hm
  have : Real.log ⌊M⌋₊ / Real.log 2 ≤ M ^ δ * (1 / (δ * Real.log 2)) := by
    rw [div_le_iff₀ hl]
    calc _ ≤ M ^ δ / δ := hlog
      _ = _ := by field_simp
  push_cast
  nlinarith [show 0 ≤ 1 / (δ * Real.log 2) by positivity]

/-- A power of `max 1 (C log 2x)` is `O_δ(x^δ)`. -/
private lemma log_sq_le {δ : ℝ} (hδ : 0 < δ) (C : ℝ) (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x → max 1 (C * Real.log (2 * x)) ^ 2 ≤ K * x ^ δ := by
  set A : ℝ := 1 + C * (2 : ℝ) ^ (δ / 2) * (2 / δ)
  have hA : 1 ≤ A := by
    have : 0 ≤ C * (2 : ℝ) ^ (δ / 2) * (2 / δ) := by positivity
    simp only [A]; linarith
  refine ⟨A ^ 2, by positivity, fun x hx => ?_⟩
  have hx0 : 0 ≤ x := by linarith
  have hxδ : 1 ≤ x ^ (δ / 2) := Real.one_le_rpow hx (by linarith)
  have hlog : Real.log (2 * x) ≤ (2 : ℝ) ^ (δ / 2) * x ^ (δ / 2) * (2 / δ) := by
    have := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 2 * x) (by linarith : 0 < δ / 2)
    rw [Real.mul_rpow (by norm_num) hx0] at this
    calc _ ≤ _ := this
      _ = _ := by field_simp
  have hm : max 1 (C * Real.log (2 * x)) ≤ A * x ^ (δ / 2) := by
    refine max_le (by nlinarith) ?_
    calc C * Real.log (2 * x) ≤ C * ((2 : ℝ) ^ (δ / 2) * x ^ (δ / 2) * (2 / δ)) :=
          mul_le_mul_of_nonneg_left hlog hC
      _ ≤ A * x ^ (δ / 2) := by
          simp only [A]
          nlinarith [show 0 ≤ C * (2 : ℝ) ^ (δ / 2) * (2 / δ) by positivity]
  calc _ ≤ (A * x ^ (δ / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) hm 2
    _ = A ^ 2 * x ^ δ := by
        rw [mul_pow, ← Real.rpow_natCast (x ^ (δ / 2)), ← Real.rpow_mul hx0]; norm_num

/-! ### The family on dyadic shells -/

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

/-- The entry of the Eisenstein family's matrix at row `a` and column `b`. -/
def familyEntry (a b : Ideal 𝓔) : ℂ := eisensteinQuadraticCharacter b a

/-- The starred shell `X < N(a) ≤ 2X` for `c = (72)`, as in Goldmakher–Louvel, §4. -/
def sieveShell (X : ℝ) : Finset (Ideal 𝓔) :=
  open Classical in
  (sieveIdeals (span {72}) (2 * X)).filter fun a => X < (absNorm a : ℝ)

lemma mem_sieveIdeals {c : Ideal 𝓔} {X : ℝ} (hX : 0 ≤ X) {a : Ideal 𝓔} :
    a ∈ sieveIdeals c X ↔ (absNorm a : ℝ) ≤ X ∧ Squarefree a ∧ IsCoprime a c := by
  simp only [sieveIdeals, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_ofPred_eq,
    Nat.le_floor_iff hX]

lemma sieveIdeals_subset_idealsLe {c : Ideal 𝓔} {X : ℝ} : sieveIdeals c X ⊆ idealsLe X := by
  intro a ha
  simp only [sieveIdeals, Finset.mem_filter] at ha
  simpa only [idealsLe] using ha.1

private lemma norm_quadraticIdealCharacter_le {n : Ideal 𝓔} (hn : AwayFromSix n) (a : Ideal 𝓔) :
    ‖quadraticIdealCharacter hn a‖ ≤ 1 := by
  by_cases h : a ≠ 0 ∧ IsCoprime a (quadraticConductor n)
  · have hsq : ‖quadraticIdealCharacter hn a‖ ^ 2 = 1 := by
      rw [← norm_pow, quadraticIdealCharacter_sq hn h.1 h.2, norm_one]
    nlinarith [norm_nonneg (quadraticIdealCharacter hn a)]
  · have h0 : quadraticIdealCharacter hn a = 0 := by
      by_contra h0
      exact h (((quadraticIdealCharacter_isRay hn).2.1 a).mp h0)
    simp [h0]

lemma norm_familyEntry_le (a b : Ideal 𝓔) : ‖familyEntry a b‖ ≤ 1 := by
  unfold familyEntry eisensteinQuadraticCharacter
  split_ifs <;> exact norm_quadraticIdealCharacter_le _ _

/-- Estimate `(E_α)` of Goldmakher–Louvel, §4, for the Eisenstein family on starred dyadic
shells, with the loss `(MN)^η` for every `η > 0`. -/
def ShellExponent (α : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
    SieveBound (sieveShell M) (sieveShell N) familyEntry (C * (M * N) ^ η * (M + N ^ α))

theorem ShellExponent.mono {α β : ℝ} (hαβ : α ≤ β) (h : ShellExponent α) : ShellExponent β := by
  intro η hη
  obtain ⟨C, hC, hb⟩ := h η hη
  refine ⟨C, hC, fun M N hM hN => (hb M N hM hN).mono ?_⟩
  gcongr

/-- The dyadic index `k` of a positive integer `n`, with `2^(k-1) < n ≤ 2^k` when `k ≥ 1`
and `n = 1` when `k = 0`. -/
private def dyadicIndex (a : Ideal 𝓔) : ℕ := Nat.size (absNorm a - 1)

private lemma dyadicIndex_le {a : Ideal 𝓔} {M : ℝ} (ha : (absNorm a : ℝ) ≤ M) :
    dyadicIndex a < Nat.size ⌊M⌋₊ + 1 :=
  Nat.lt_succ_of_le (Nat.size_le_size (by
    have : absNorm a ≤ ⌊M⌋₊ := Nat.le_floor ha
    omega))

private lemma norm_of_dyadicIndex_zero {a : Ideal 𝓔} (h : dyadicIndex a = 0) :
    (absNorm a : ℝ) ≤ 1 := by
  have : absNorm a - 1 = 0 := Nat.size_eq_zero.mp h
  exact_mod_cast (by omega : absNorm a ≤ 1)

private lemma norm_of_dyadicIndex_pos {a : Ideal 𝓔} {k : ℕ} (hk : 1 ≤ k)
    (h : dyadicIndex a = k) :
    (2 : ℝ) ^ (k - 1) < absNorm a ∧ (absNorm a : ℝ) ≤ 2 * 2 ^ (k - 1) := by
  have hlt : 2 ^ (k - 1) ≤ absNorm a - 1 := Nat.lt_size.mp (by unfold dyadicIndex at h; omega)
  have hle : absNorm a - 1 < 2 ^ k := Nat.size_le.mp (by unfold dyadicIndex at h; omega)
  have hk' : 2 ^ k = 2 * 2 ^ (k - 1) := by rw [← pow_succ']; congr 1; omega
  constructor
  · exact_mod_cast (by omega : 2 ^ (k - 1) < absNorm a)
  · exact_mod_cast (by omega : absNorm a ≤ 2 * 2 ^ (k - 1))

/-- A fibre of positive dyadic index lies in a shell. -/
private lemma fibre_subset_shell {X : ℝ} (hX : 1 ≤ X) {k : ℕ} (hk : 1 ≤ k) :
    (sieveIdeals (span {72}) X).filter (dyadicIndex · = k) ⊆ sieveShell (2 ^ (k - 1)) := by
  classical
  intro a ha
  rw [Finset.mem_filter, mem_sieveIdeals (by linarith)] at ha
  obtain ⟨h1, h2⟩ := norm_of_dyadicIndex_pos hk ha.2
  simp only [sieveShell, Finset.mem_filter, mem_sieveIdeals (by positivity : (0 : ℝ) ≤ 2 * 2 ^ _)]
  exact ⟨⟨h2, ha.1.2⟩, h1⟩

/-- Goldmakher–Louvel, §4, (6) in the hand proof: `(E_α)` on dyadic shells gives the bound
on the full cutoffs `N(a) ≤ M`, `N(b) ≤ N`, with a larger loss `(MN)^η`. -/
theorem fullCutoff_of_shellExponent {α : ℝ} (hα : 1 ≤ α) (h : ShellExponent α) {η : ℝ}
    (hη : 0 < η) : ∃ C : ℝ, 0 ≤ C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
      SieveBound (sieveIdeals (span {72}) M) (sieveIdeals (span {72}) N) familyEntry
        (C * (M * N) ^ η * (M + N ^ α)) := by
  classical
  obtain ⟨C₀, hC₀, hshell⟩ := h (η / 2) (by linarith)
  obtain ⟨K, hK⟩ := exists_card_idealsLe_le
  obtain ⟨D, hD, hcount⟩ := card_dyadic_le (by linarith : 0 < η / 4)
  have hK0 : 0 ≤ K := by
    have := hK 1 le_rfl
    nlinarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (idealsLe 1).card)]
  set C₁ : ℝ := C₀ + 2 * K ^ 2
  refine ⟨D ^ 2 * C₁, by positivity, fun M N hM hN => ?_⟩
  have hM0 : 0 ≤ M := by linarith
  have hN0 : 0 ≤ N := by linarith
  have hMN : 1 ≤ M * N := one_le_mul_of_one_le_of_one_le hM hN
  have hNα : N ≤ N ^ α := by
    simpa using Real.rpow_le_rpow_of_exponent_le hN hα
  have hMNη : 1 ≤ (M * N) ^ (η / 2) := Real.one_le_rpow hMN (by linarith)
  set B : ℝ := C₁ * (M * N) ^ (η / 2) * (M + N ^ α)
  have hcard (X : ℝ) (hX : 1 ≤ X) (k : ℕ) :
      (((sieveIdeals (span {72}) X).filter (dyadicIndex · = k)).card : ℝ) ≤ K * X :=
    (Nat.cast_le.mpr (Finset.card_le_card ((Finset.filter_subset _ _).trans
      sieveIdeals_subset_idealsLe))).trans (hK X hX)
  have hcard0 (X : ℝ) (hX : 1 ≤ X) :
      (((sieveIdeals (span {72}) X).filter (dyadicIndex · = 0)).card : ℝ) ≤ K := by
    have hsub : (sieveIdeals (span {72}) X).filter (dyadicIndex · = 0) ⊆ idealsLe 1 := by
      intro a ha
      rw [Finset.mem_filter, mem_sieveIdeals (by linarith)] at ha
      exact (mem_idealsLe zero_le_one).mpr (norm_of_dyadicIndex_zero ha.2)
    simpa using (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hK 1 le_rfl)
  have hpow {X : ℝ} (hX : 0 ≤ X) {k : ℕ} (hk : 1 ≤ k) (hkX : k < Nat.size ⌊X⌋₊ + 1) :
      (2 : ℝ) ^ (k - 1) ≤ X := by
    have : 2 ^ (k - 1) ≤ ⌊X⌋₊ := Nat.lt_size.mp (by omega)
    exact (by exact_mod_cast this : (2 : ℝ) ^ (k - 1) ≤ ⌊X⌋₊).trans (Nat.floor_le hX)
  have hblock (i : ℕ) (hiI : i < Nat.size ⌊M⌋₊ + 1) (j : ℕ) (hjJ : j < Nat.size ⌊N⌋₊ + 1) :
      SieveBound ((sieveIdeals (span {72}) M).filter (dyadicIndex · = i))
        ((sieveIdeals (span {72}) N).filter (dyadicIndex · = j)) familyEntry B := by
    rcases Nat.eq_zero_or_pos i with hi | hi
    · refine (SieveBound.of_norm_le_one norm_familyEntry_le).mono ?_
      rw [hi]
      calc _ ≤ K * (K * N) := mul_le_mul (hcard0 M hM) (hcard N hN j) (by positivity) hK0
        _ ≤ 2 * K ^ 2 * 1 * (M + N ^ α) := by nlinarith [sq_nonneg K]
        _ ≤ C₁ * (M * N) ^ (η / 2) * (M + N ^ α) := by
            gcongr
            · simp only [C₁]; linarith
    rcases Nat.eq_zero_or_pos j with hj | hj
    · refine (SieveBound.of_norm_le_one norm_familyEntry_le).mono ?_
      rw [hj]
      calc _ ≤ K * M * K := mul_le_mul (hcard M hM i) (hcard0 N hN) (by positivity)
            (by positivity)
        _ ≤ 2 * K ^ 2 * 1 * (M + N ^ α) := by
            nlinarith [sq_nonneg K, Real.rpow_nonneg hN0 α]
        _ ≤ C₁ * (M * N) ^ (η / 2) * (M + N ^ α) := by
            gcongr
            · simp only [C₁]; linarith
    have hX1 : (1 : ℝ) ≤ 2 ^ (i - 1) := one_le_pow₀ (by norm_num)
    have hY1 : (1 : ℝ) ≤ 2 ^ (j - 1) := one_le_pow₀ (by norm_num)
    have hXM := hpow hM0 hi hiI
    have hYN := hpow hN0 hj hjJ
    refine ((hshell _ _ hX1 hY1).restrict (fibre_subset_shell hM hi)
      (fibre_subset_shell hN hj)).mono ?_
    calc _ ≤ C₀ * (M * N) ^ (η / 2) * (M + N ^ α) := by gcongr
      _ ≤ B := by
          simp only [B]
          gcongr
          simp only [C₁]
          nlinarith [sq_nonneg K]
  have hkeyM (a) (ha : a ∈ sieveIdeals (span {72}) M) :
      dyadicIndex a ∈ Finset.range (Nat.size ⌊M⌋₊ + 1) :=
    Finset.mem_range.mpr (dyadicIndex_le ((mem_sieveIdeals hM0).mp ha).1)
  have hkeyN (b) (hb : b ∈ sieveIdeals (span {72}) N) :
      dyadicIndex b ∈ Finset.range (Nat.size ⌊N⌋₊ + 1) :=
    Finset.mem_range.mpr (dyadicIndex_le ((mem_sieveIdeals hN0).mp hb).1)
  refine (SieveBound.of_row_fibres _ dyadicIndex hkeyM fun i hi =>
    SieveBound.of_col_fibres _ dyadicIndex (fun b hb => hkeyN b hb) fun j hj =>
      hblock i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)).mono ?_
  rw [Finset.card_range, Finset.card_range]
  have hcM := hcount M hM
  have hcN := hcount N hN
  have hsplit : M ^ (η / 4) * N ^ (η / 4) * (M * N) ^ (η / 2) ≤ (M * N) ^ η := by
    rw [← Real.mul_rpow hM0 hN0, ← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hMN (by linarith)
  have hB0 : 0 ≤ C₁ * (M + N ^ α) := by positivity
  calc _ ≤ (D * M ^ (η / 4)) * ((D * N ^ (η / 4)) * B) := by gcongr
    _ = D ^ 2 * (M ^ (η / 4) * N ^ (η / 4) * (M * N) ^ (η / 2)) * (C₁ * (M + N ^ α)) := by
        simp only [B]; ring
    _ ≤ D ^ 2 * (M * N) ^ η * (C₁ * (M + N ^ α)) := by gcongr
    _ = _ := by ring

/-! ### The iteration -/

/-- Goldmakher–Louvel, Theorem 4.3, for the Eisenstein family on starred dyadic shells:
`B(M, N) ≪_ε (MN)^ε (M + N + N^(2α-1) M^(1-α))`. -/
def TheoremFourThree (α : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ M N : ℝ, 1 ≤ M → 1 ≤ N →
    SieveBound (sieveShell M) (sieveShell N) familyEntry
      (C * (M * N) ^ ε * (M + N + N ^ (2 * α - 1) * M ^ (1 - α)))

/-- Goldmakher–Louvel, Theorem 4.3: `(E_α)` implies the bound of `TheoremFourThree α`.
Here it is required only for `1 < α ≤ 2`. This is a proof obligation, not a cited result. -/
def TheoremFourThreeStep : Prop :=
  ∀ α : ℝ, 1 < α → α ≤ 2 → ShellExponent α → TheoremFourThree α

/-- Row enlargement, after Heath-Brown, Lemma 9, and Goldmakher–Louvel, §4: for
`T ≥ max(1, C log(2XN))`, a bound for the rows of norm in `(TX, 2TX]` gives a fixed multiple
of it for the rows of norm in `(X, 2X]`. This is a proof obligation, not a cited result. -/
def RowEnlargement : Prop :=
  ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ ∀ X N T B : ℝ, 1 ≤ X → 1 ≤ N → 1 ≤ T →
    C * Real.log (2 * X * N) ≤ T → 0 ≤ B →
    SieveBound (sieveShell (T * X)) (sieveShell N) familyEntry B →
    SieveBound (sieveShell X) (sieveShell N) familyEntry (c * B)

/-- Goldmakher–Louvel, §4, deduction of `(E_{2-1/α})` from Theorem 4.3 at `α`: with
`T = N^(2-1/α)`, either `T ≪ M log(2MN)` and the last term of Theorem 4.3 is `O(M log² 2MN)`,
or row enlargement compares the rows at `M` with the rows at `T`. -/
theorem shellExponent_step {α : ℝ} (hα : 1 < α) (hα2 : α ≤ 2) (h43 : TheoremFourThree α)
    (hrow : RowEnlargement) : ShellExponent (2 - 1 / α) := by
  intro η hη
  obtain ⟨C₁, hC₁, h43⟩ := h43 (η / 3) (by linarith)
  obtain ⟨C₀, c, hC₀, hc, hrow⟩ := hrow
  obtain ⟨K, hK, hlog⟩ := log_sq_le (by linarith : 0 < η / 3) C₀ hC₀
  refine ⟨C₁ * (1 + K) + 3 * c * C₁, by positivity, fun M N hM hN => ?_⟩
  have hM0 : 0 < M := by linarith
  have hN0 : 0 < N := by linarith
  have hMN : 1 ≤ M * N := one_le_mul_of_one_le_of_one_le hM hN
  have hMNη : 1 ≤ (M * N) ^ (η / 3) := Real.one_le_rpow hMN (by linarith)
  set β : ℝ := 2 - 1 / α
  have hα0 : 0 < α := by linarith
  have hβ1 : 1 ≤ β := by
    have : 1 / α ≤ 1 := by rw [div_le_one hα0]; linarith
    simp only [β]; linarith
  set T₀ : ℝ := N ^ β
  have hT₀0 : 0 < T₀ := Real.rpow_pos_of_pos hN0 β
  have hNT : N ≤ T₀ := by simpa using Real.rpow_le_rpow_of_exponent_le hN hβ1
  have hT₀α : T₀ ^ α = N ^ (2 * α - 1) := by
    rw [← Real.rpow_mul hN0.le]; congr 1; simp only [β]; field_simp
  have hpos : 0 ≤ (M + N ^ β) := by positivity
  set m : ℝ := max 1 (C₀ * Real.log (2 * (M * N)))
  have hm1 : 1 ≤ m := le_max_left _ _
  rcases lt_or_ge T₀ (M * m) with hsmall | hlarge
  · -- The last term of Theorem 4.3 is at most `M m^α ≤ M m²`.
    have hlast : N ^ (2 * α - 1) * M ^ (1 - α) ≤ M * (K * (M * N) ^ (η / 3)) := by
      rw [← hT₀α]
      calc T₀ ^ α * M ^ (1 - α) ≤ (M * m) ^ α * M ^ (1 - α) := by
            gcongr
        _ = M * m ^ α := by
            rw [Real.mul_rpow hM0.le (by linarith), mul_assoc, mul_comm (m ^ α),
              ← mul_assoc, ← Real.rpow_add hM0]
            simp
        _ ≤ M * m ^ (2 : ℝ) := by
            gcongr
        _ ≤ M * (K * (M * N) ^ (η / 3)) := by
            gcongr
            rw [Real.rpow_two]
            simpa only [m, mul_assoc] using hlog (M * N) hMN
    refine (h43 M N hM hN).mono ?_
    calc C₁ * (M * N) ^ (η / 3) * (M + N + N ^ (2 * α - 1) * M ^ (1 - α))
        ≤ C₁ * (M * N) ^ (η / 3) * ((1 + K) * (M * N) ^ (η / 3) * (M + N ^ β)) := by
          gcongr
          have hKx : 0 ≤ K * (M * N) ^ (η / 3) := by positivity
          nlinarith [Real.rpow_nonneg hN0.le β]
      _ = C₁ * (1 + K) * ((M * N) ^ (η / 3) * (M * N) ^ (η / 3)) * (M + N ^ β) := by ring
      _ ≤ C₁ * (1 + K) * (M * N) ^ η * (M + N ^ β) := by
          gcongr
          rw [← Real.rpow_add (by linarith)]
          exact Real.rpow_le_rpow_of_exponent_le hMN (by linarith)
      _ ≤ (C₁ * (1 + K) + 3 * c * C₁) * (M * N) ^ η * (M + N ^ β) := by
          gcongr
          nlinarith [mul_nonneg hc hC₁]
  · -- Enlarge the rows from `M` to `T₀`.
    set T : ℝ := T₀ / M
    have hT : M * m ≤ T * M := by simp only [T]; rw [div_mul_cancel₀ _ hM0.ne']; exact hlarge
    have hT1 : 1 ≤ T := le_of_mul_le_mul_right (by nlinarith) hM0
    have hTlog : C₀ * Real.log (2 * M * N) ≤ T := by
      have : m ≤ T := le_of_mul_le_mul_left (by linarith) hM0
      have hm' : C₀ * Real.log (2 * M * N) ≤ m := by
        rw [mul_assoc 2 M N]; exact le_max_right _ _
      exact hm'.trans this
    have hTM : T * M = T₀ := by simp only [T]; rw [div_mul_cancel₀ _ hM0.ne']
    have hT₀1 : 1 ≤ T₀ := hN.trans hNT
    have hdual : N ^ (2 * α - 1) * T₀ ^ (1 - α) = T₀ := by
      rw [← hT₀α, ← Real.rpow_add hT₀0]; simp
    have hT₀N : T₀ * N ≤ (M * N) ^ 3 := by
      have hT₀2 : T₀ ≤ N ^ 2 := by
        have hβ2 : β ≤ 2 := by
          have : 0 < 1 / α := by positivity
          simp only [β]; linarith
        simpa using Real.rpow_le_rpow_of_exponent_le hN hβ2
      have : N ≤ M * N := le_mul_of_one_le_left hN0.le hM
      calc T₀ * N ≤ N ^ 2 * N := by gcongr
        _ = N ^ 3 := by ring
        _ ≤ _ := by gcongr
    set B : ℝ := 3 * C₁ * (M * N) ^ η * N ^ β
    have hB : SieveBound (sieveShell (T * M)) (sieveShell N) familyEntry B := by
      rw [hTM]
      refine (h43 T₀ N hT₀1 hN).mono ?_
      rw [hdual]
      calc C₁ * (T₀ * N) ^ (η / 3) * (T₀ + N + T₀) ≤ C₁ * ((M * N) ^ 3) ^ (η / 3) * (3 * T₀) := by
            have h1 : (T₀ * N) ^ (η / 3) ≤ ((M * N) ^ 3) ^ (η / 3) :=
              Real.rpow_le_rpow (by positivity) hT₀N (by linarith)
            have h2 : T₀ + N + T₀ ≤ 3 * T₀ := by linarith
            exact mul_le_mul (mul_le_mul_of_nonneg_left h1 hC₁) h2 (by positivity)
              (by positivity)
        _ = B := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            simp only [B, T₀]; ring_nf
    refine (hrow M N T B hM hN hT1 hTlog (by positivity) hB).mono ?_
    calc c * B = 3 * c * C₁ * (M * N) ^ η * N ^ β := by simp only [B]; ring
      _ ≤ (C₁ * (1 + K) + 3 * c * C₁) * (M * N) ^ η * (M + N ^ β) := by
          have h0 : 0 ≤ C₁ * (1 + K) := by positivity
          have h1 : 0 ≤ (M * N) ^ η := by positivity
          have h2 : 0 ≤ N ^ β := by positivity
          have h3 : 0 ≤ 3 * c * C₁ := by positivity
          nlinarith [mul_nonneg (mul_nonneg h0 h1) hpos, mul_nonneg (mul_nonneg h3 h1) hM0.le]

/-- Goldmakher–Louvel, §4: from `(E₂)` and the step `(E_α) ⇒ (E_{2-1/α})` on `(1, 2]`, the
estimates `(E_{1+1/(j+1)})` hold for every `j`, hence `(E_α)` for every `α > 1`. -/
theorem shellExponent_of_iteration (h2 : ShellExponent 2)
    (hstep : ∀ α : ℝ, 1 < α → α ≤ 2 → ShellExponent α → ShellExponent (2 - 1 / α))
    {α : ℝ} (hα : 1 < α) : ShellExponent α := by
  have hj : ∀ j : ℕ, ShellExponent (1 + 1 / ((j : ℝ) + 1)) := by
    intro j
    induction j with
    | zero => norm_num; exact h2
    | succ j ih =>
        have hj0 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        have h := hstep _ (by simp only [lt_add_iff_pos_right]; positivity)
          (by
          have : 1 / ((j : ℝ) + 1) ≤ 1 := by rw [div_le_one hj0]; linarith
          linarith) ih
        convert h using 1
        push_cast
        field_simp
        ring
  obtain ⟨j, hj'⟩ := exists_nat_one_div_lt (by linarith : 0 < α - 1)
  exact (hj j).mono (by linarith)

/-- Every `(E_α)` with `α > 1` gives the full-cutoff bound `EisensteinGoldmakherLouvel`. -/
theorem eisensteinGoldmakherLouvel_of_shellExponent
    (h : ∀ α : ℝ, 1 < α → ShellExponent α) : EisensteinGoldmakherLouvel := by
  intro _ ε hε
  obtain ⟨C, hC, hb⟩ := fullCutoff_of_shellExponent (α := 1 + ε / 2) (by linarith)
    (h _ (by linarith)) (η := ε / 2) (by linarith)
  refine ⟨C, hC, fun M N hM hN => (hb M N hM hN).mono ?_⟩
  have hMN : 1 ≤ M * N := one_le_mul_of_one_le_of_one_le hM hN
  have hN0 : 0 < N := by linarith
  have hx : 1 ≤ (M * N) ^ (ε / 2) := Real.one_le_rpow hMN (by linarith)
  have hNε : N ^ (1 + ε / 2) ≤ N * (M * N) ^ (ε / 2) := by
    rw [Real.rpow_add hN0, Real.rpow_one]
    gcongr
    exact le_mul_of_one_le_left hN0.le hM
  calc C * (M * N) ^ (ε / 2) * (M + N ^ (1 + ε / 2))
      ≤ C * (M * N) ^ (ε / 2) * ((M * N) ^ (ε / 2) * (M + N)) := by
        gcongr
        nlinarith
    _ = C * ((M * N) ^ (ε / 2) * (M * N) ^ (ε / 2)) * (M + N) := by ring
    _ = C * (M * N) ^ ε * (M + N) := by rw [← Real.rpow_add (by linarith)]; ring_nf

/-- `EisensteinGoldmakherLouvel` from the three obligations of the Goldmakher–Louvel
argument: the initial estimate `(E₂)`, Theorem 4.3, and row enlargement. -/
theorem eisensteinGoldmakherLouvel_of_obligations (h2 : ShellExponent 2)
    (h43 : TheoremFourThreeStep) (hrow : RowEnlargement) : EisensteinGoldmakherLouvel :=
  eisensteinGoldmakherLouvel_of_shellExponent fun _ hα =>
    shellExponent_of_iteration h2
      (fun α h1 h2' hE => shellExponent_step h1 h2' (h43 α h1 h2' hE) hrow) hα

end Masullo.QRH.MeanSquare
