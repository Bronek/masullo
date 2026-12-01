import Masullo.QRH.MeanSquare.SieveErrorCore

/-!
# The five errors at fixed gcd

In [§4, (12a)](../../../docs/gl-sieve/report.md#eq-12a), on a reduced pair `(b, c)` each error kernel is a
sum over outer indices of `α(b) α'(c) χ_b(a) χ_c(a) Σ_{d ∣ b c} μ(d) τ(a, d)`
(`norm_pairForm_le_sum`): on the dual side `Ψ(e) Ψ(a₁ a₂) = Q_b(y) Q_c(y) χ_b(a₂) χ_c(a₂)` for a
generator `y` of `e a₁` (`dualChar_eq`), on the direct side `d ∣ s g b c` splits off its
`s g` part. `exists_error_separation` then bounds each outer term.
-/

noncomputable section

open NumberField Ideal Finset
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

section generic

variable {N : ℝ} {g : Ideal 𝓔} {u : QuadraticFamilyClass} {z : Ideal 𝓔 → ℂ}

/-- A kernel that is, on supported reduced pairs, a sum of separated outer terms. -/
theorem norm_pairForm_le_sum {ι : Type*} (O : Finset ι) (R : ι → Finset (Ideal 𝓔))
    (α α' : ι → Ideal 𝓔 → ℂ) (F : ι → Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → ℂ)
    {κ : Ideal 𝓔 → Ideal 𝓔 → ℂ}
    (h : ∀ b c, b ∈ sieveShell (N / absNorm g) → c ∈ sieveShell (N / absNorm g) →
      IsCoprime b c → reducedCoeff N g u z b ≠ 0 → reducedCoeff N g u z c ≠ 0 →
      κ b c = ∑ o ∈ O, ∑ a ∈ R o, α o b * α' o c * F o a b c) :
    ‖pairForm N g u z κ‖ ≤ ∑ o ∈ O, ∑ a ∈ R o,
      ‖∑ p ∈ reducedPairs (N / absNorm g), (reducedCoeff N g u z p.1 * α o p.1) *
        (conj (reducedCoeff N g u z p.2) * α' o p.2) * F o a p.1 p.2‖ := by
  rw [pairForm_congr h, pairForm_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun o _ => ?_)
  rw [pairForm_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => le_of_eq ?_)
  unfold pairForm
  congr 1
  exact Finset.sum_congr rfl fun p _ => by ring

open Classical in
/-- `exists_error_separation` for a kernel that separates on supported reduced pairs, with
`#O` outer terms and column factors bounded by `λ`. -/
theorem exists_pairForm_le_core {η : ℝ} (hη : 0 < η) : ∃ C ≥ (0 : ℝ),
    ∀ Lb : ℝ → ℝ → ℝ, IsCutoffBound Lb → ∀ B : ℝ, 1 ≤ B →
    ∀ (N : ℝ) (g : Ideal 𝓔) (u : QuadraticFamilyClass) (z : Ideal 𝓔 → ℂ), 1 ≤ N / absNorm g →
    ∀ rows : Finset (Ideal 𝓔), rows ⊆ sieveIdeals (span {72}) (2 * B) →
    ∀ {ι : Type} (O : Finset ι) (α α' : ι → Ideal 𝓔 → ℂ) (τ : ι → Ideal 𝓔 → Ideal 𝓔 → ℂ)
      (t : ι → ℕ → ℕ → ℝ) {Wt lam : ℝ} {κ : Ideal 𝓔 → Ideal 𝓔 → ℂ}, 0 ≤ Wt →
      (∀ o ∈ O, ∀ b ∈ sieveShell (N / absNorm g), ‖α o b‖ ≤ lam ∧ ‖α' o b‖ ≤ lam) →
      (∀ o ∈ O, ∀ a ∈ rows, ∀ i k : ℕ, ∀ d₁ ∈ divisorBlock ((2 : ℝ) ^ i),
        ∀ d₂ ∈ divisorBlock ((2 : ℝ) ^ k), ‖τ o a (d₁ * d₂)‖ ≤ t o i k) →
      (∀ o ∈ O, ∀ i k : ℕ, (2 : ℝ) ^ i ≤ 2 * (N / absNorm g) →
        (2 : ℝ) ^ k ≤ 2 * (N / absNorm g) →
        t o i k * √((2 : ℝ) ^ i * 2 ^ k) * √(Lb (2 * B) (2 * (N / absNorm g) / 2 ^ i) *
          Lb (2 * B) (2 * (N / absNorm g) / 2 ^ k)) ≤ Wt) →
      (∀ b c, b ∈ sieveShell (N / absNorm g) → c ∈ sieveShell (N / absNorm g) →
        IsCoprime b c → reducedCoeff N g u z b ≠ 0 → reducedCoeff N g u z c ≠ 0 →
        κ b c = ∑ o ∈ O, ∑ a ∈ rows, α o b * α' o c *
          ((familyEntry a b * familyEntry a c) * ∑ d ∈ idealDivisors (b * c), mu d * τ o a d)) →
      ‖pairForm N g u z κ‖ ≤
        C * (2 * (N / absNorm g) + 1) ^ η * O.card * Wt * lam ^ 2 * localNormSq N g u z := by
  obtain ⟨C, hC0, hC⟩ := exists_error_separation hη
  refine ⟨C, hC0, fun Lb hLb B hB N g u z hP rows hrows ι O α α' τ t Wt lam κ hWt hα hτ hW hκ =>
    ?_⟩
  set P := N / absNorm g
  set w := reducedCoeff N g u z
  set Z := localNormSq N g u z
  have hZ := sum_reducedCoeff_sq_le N g u z
  have hv : ∀ o ∈ O, ∀ f : Ideal 𝓔 → ℂ, (∀ b ∈ sieveShell P, ‖f b‖ ≤ lam) →
      √(∑ b ∈ sieveShell P, ‖w b * f b‖ ^ 2) ≤ |lam| * √Z := by
    intro o ho f hf
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (sq_nonneg _)]
    refine Real.sqrt_le_sqrt ?_
    calc ∑ b ∈ sieveShell P, ‖w b * f b‖ ^ 2 ≤ ∑ b ∈ sieveShell P, lam ^ 2 * ‖w b‖ ^ 2 :=
          Finset.sum_le_sum fun b hb => by
            rw [norm_mul, mul_pow, mul_comm]
            gcongr
            exact hf b hb
      _ = lam ^ 2 * ∑ b ∈ sieveShell P, ‖w b‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ lam ^ 2 * Z := by gcongr
  refine (norm_pairForm_le_sum O (fun _ => rows) α α' _ hκ).trans ?_
  have hterm : ∀ o ∈ O, ∑ a ∈ rows, ‖∑ p ∈ reducedPairs P, (w p.1 * α o p.1) *
      (conj (w p.2) * α' o p.2) * ((familyEntry a p.1 * familyEntry a p.2) *
        ∑ d ∈ idealDivisors (p.1 * p.2), mu d * τ o a d)‖ ≤
      C * (2 * P + 1) ^ η * Wt * lam ^ 2 * Z := by
    intro o ho
    have h := hC Lb hLb B P hB hP rows hrows (fun b => w b * α o b)
      (fun c => conj (w c) * α' o c) (τ o) (t o) hWt (hτ o ho) (hW o ho)
    have h1 := hv o ho (α o) fun b hb => (hα o ho b hb).1
    have h2 : √(∑ c ∈ sieveShell P, ‖conj (w c) * α' o c‖ ^ 2) ≤ |lam| * √Z := by
      have := hv o ho (α' o) fun b hb => (hα o ho b hb).2
      simpa only [norm_mul, RCLike.norm_conj] using this
    have e : ∀ a, ∑ p ∈ reducedPairs P, (w p.1 * α o p.1) * (conj (w p.2) * α' o p.2) *
        ((familyEntry a p.1 * familyEntry a p.2) *
          ∑ d ∈ idealDivisors (p.1 * p.2), mu d * τ o a d) =
        ∑ p ∈ reducedPairs P, (w p.1 * α o p.1) * (conj (w p.2) * α' o p.2) *
          (familyEntry a p.1 * familyEntry a p.2) *
          ∑ d ∈ idealDivisors (p.1 * p.2), mu d * τ o a d :=
      fun a => Finset.sum_congr rfl fun p _ => by ring
    simp only [e]
    refine h.trans ?_
    have hc : 0 ≤ C * (2 * P + 1) ^ η * Wt := by positivity
    calc C * (2 * P + 1) ^ η * Wt * √(∑ b ∈ sieveShell P, ‖w b * α o b‖ ^ 2) *
          √(∑ c ∈ sieveShell P, ‖conj (w c) * α' o c‖ ^ 2)
        ≤ C * (2 * P + 1) ^ η * Wt * (|lam| * √Z) * (|lam| * √Z) := by gcongr
      _ = C * (2 * P + 1) ^ η * Wt * lam ^ 2 * Z := by
        rw [show C * (2 * P + 1) ^ η * Wt * (|lam| * √Z) * (|lam| * √Z) =
          C * (2 * P + 1) ^ η * Wt * (|lam| * |lam|) * (√Z * √Z) by ring, abs_mul_abs_self,
          Real.mul_self_sqrt ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hZ)]
        ring
  calc _ ≤ ∑ o ∈ O, C * (2 * P + 1) ^ η * Wt * lam ^ 2 * Z := Finset.sum_le_sum hterm
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end generic

open Classical in
/-- `Q_b(y)`, the quadratic residue symbol `(y / b)₂` for `b` away from six, else `0`. -/
def resid (y : 𝓔) (b : Ideal 𝓔) : ℂ := if h : AwayFromSix b then quadraticResidue h y else 0

lemma norm_resid_le (y : 𝓔) (b : Ideal 𝓔) : ‖resid y b‖ ≤ 1 := by
  unfold resid
  split_ifs with h
  · by_cases hc : IsCoprime b (span {y})
    · rcases sq_eq_one_iff.mp (quadraticResidue_sq h hc) with e | e <;> simp [e]
    · have hz : quadraticResidue h y = 0 := by_contra fun h' =>
        hc ((quadraticResidue_ne_zero h).mp h')
      simp [hz]
  · simp

/-- The dual-side character on a reduced pair separates into `b`- and `c`-factors. -/
theorem dualChar_eq (quad : DeloupTuraevTheorem1) {b c e a₁ a₂ : Ideal 𝓔} (h : IsReducedPair b c)
    (he : e ≠ ⊥) (ha₁ : a₁ ≠ ⊥) (ha₂ : AwayFromSix a₂) :
    eisensteinQuadraticCharacter (b * c) e * eisensteinQuadraticCharacter (b * c) a₁ *
        eisensteinQuadraticCharacter (b * c) a₂ =
      resid (generator (e * a₁)) b * resid (generator (e * a₁)) c *
        (familyEntry a₂ b * familyEntry a₂ c) := by
  have hy : generator (e * a₁) ≠ 0 := generator_ne_zero' (mul_ne_zero he ha₁)
  rw [← map_mul, ← span_generator (e * a₁), pairCharacter_span quad h hy, span_generator,
    familyEntry, familyEntry, eisensteinQuadraticCharacter_mul h.left.1 h.right.1 ha₂]
  simp only [resid, h.left.1, h.right.1, dite_true]

namespace BlockData

variable (D : BlockData)

/-- A row of block `i` is starred with `2^i ≤ N a ≤ 2^(i+1)`. -/
lemma mem_rows {a : Ideal 𝓔} (ha : a ∈ D.rows) :
    Starred a ∧ (2 : ℝ) ^ D.i ≤ absNorm a ∧ (absNorm a : ℝ) ≤ 2 * 2 ^ D.i ∧
      a ∈ sieveIdeals (span {72}) (2 * 2 ^ D.i) := by
  classical
  obtain ⟨ha, hi⟩ := Finset.mem_filter.mp ha
  have hs := starred_of_mem_sieveIdeals' ha
  obtain ⟨-, hsq, hcop⟩ := mem_sieveIdeals'.mp ha
  set n := absNorm a
  have hn : 1 ≤ n := Nat.pos_of_ne_zero (by rw [Ne, absNorm_eq_zero_iff]; exact hs.1.1)
  have key : 2 ^ D.i ≤ n ∧ n ≤ 2 * 2 ^ D.i := by
    rcases Nat.eq_zero_or_pos (n - 1) with h0 | h0
    · rw [h0, Nat.size_zero] at hi
      rw [← hi]; omega
    · have hsz : 0 < Nat.size (n - 1) := Nat.size_pos.mpr h0
      have h1 : D.i < Nat.size (n - 1) := by omega
      have h2 : Nat.size (n - 1) ≤ D.i + 1 := by omega
      have h3 := Nat.lt_size.mp h1
      have h4 := Nat.size_le.mp h2
      rw [pow_succ] at h4
      omega
  have k1 : ((2 ^ D.i : ℕ) : ℝ) ≤ n := by exact_mod_cast key.1
  have k2 : (n : ℝ) ≤ ((2 * 2 ^ D.i : ℕ) : ℝ) := by exact_mod_cast key.2
  push_cast at k1 k2
  exact ⟨hs, k1, k2, mem_sieveIdeals'.mpr ⟨k2, hsq, hcop⟩⟩

open Classical in
/-- The divisor weight of a dual error with term `V' ↦ V' T(V')`. -/
def dualTau (pred : ℝ → ℝ → Prop) (T : ℝ → ℂ) (b c e a₁ a₂ d : Ideal 𝓔) : ℂ :=
  if pred (D.dualV₀ e) (absNorm d) then
    T (D.dualV b c e a₁ a₂ / absNorm d) * (√D.M : ℝ) * (mu e * invSqrtNorm e) *
      invSqrtNorm a₁ * invSqrtNorm a₂ * invNorm d
  else 0

/-- On a reduced pair the dual error with term `V' ↦ V' T(V')` separates. -/
theorem dualSum_mul_eq (quad : DeloupTuraevTheorem1) (hM : 0 < D.M) (hg : D.g ≠ ⊥)
    {b c : Ideal 𝓔} (h : IsReducedPair b c) (pred : ℝ → ℝ → Prop) (T : ℝ → ℂ) :
    D.dualSum pred (fun V' => V' * T V') b c =
      ∑ o ∈ idealDivisors (sixRad * D.g) ×ˢ idealDivisors sixRad, ∑ a₂ ∈ D.rows,
        resid (generator (o.1 * o.2)) b * resid (generator (o.1 * o.2)) c *
          ((familyEntry a₂ b * familyEntry a₂ c) *
            ∑ d ∈ idealDivisors (b * c), mu d * D.dualTau pred T b c o.1 o.2 a₂ d) := by
  classical
  have hb : b ≠ ⊥ := h.left.1.1
  have hc : c ≠ ⊥ := h.right.1.1
  have hsg : sixRad * D.g ≠ ⊥ := mul_ne_zero sixRad_ne_bot hg
  have hbc : b * c ≠ ⊥ := mul_ne_zero hb hc
  rw [dualSum, Finset.sum_product]
  refine Finset.sum_congr rfl fun e he => Finset.sum_congr rfl fun a₁ ha₁ =>
    Finset.sum_congr rfl fun a₂ ha₂ => ?_
  have he0 := ne_bot_of_mem_idealDivisors hsg he
  have ha₁0 := ne_bot_of_mem_idealDivisors sixRad_ne_bot ha₁
  have ha₂s : Starred a₂ := starred_of_mem_sieveIdeals' (Finset.mem_filter.mp ha₂).1
  have hχ := dualChar_eq quad h he0 ha₁0 ha₂s.1
  simp only
  rw [Finset.sum_filter, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  unfold dualTau
  split_ifs with hp
  · rw [dualCoeff_mul_term D hM hb hc he0 ha₁0 ha₂s.1.1 (ne_bot_of_mem_idealDivisors hbc hd)]
    simp only [halfChar_apply]
    linear_combination (T (D.dualV b c e a₁ a₂ / absNorm d) * (√D.M : ℝ) * mu e *
      invSqrtNorm e * invSqrtNorm a₁ * invSqrtNorm a₂ * mu d * invNorm d) * hχ
  · simp

end BlockData

/-! ### The weights -/

/-- Apply the cut-off bound `C (X Y)^ρ (Y + X^α)` from [§5, (13)](../../../docs/gl-sieve/report.md#eq-13) at rows `2B` and columns `2P/D_i`, against a
weight `q ≤ min(m √D, A/√D)`. -/
theorem cutoff_weight_le {Ct ρ α q m A B P D₁ D₂ : ℝ} (hCt : 0 ≤ Ct) (hρ : 0 ≤ ρ) (hq : 0 ≤ q)
    (hm : 0 ≤ m) (hA : 0 ≤ A) (hB : 1 ≤ B) (hP : 1 ≤ P) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hqm : q ≤ m * √(D₁ * D₂)) (hqA : q ≤ A / √(D₁ * D₂)) :
    q * √((Ct * (2 * B * (2 * P / D₁)) ^ ρ * (2 * P / D₁ + (2 * B) ^ α)) *
        (Ct * (2 * B * (2 * P / D₂)) ^ ρ * (2 * P / D₂ + (2 * B) ^ α))) ≤
      Ct * (4 * B * P) ^ ρ * (3 * (m * P) + 2 * (A * (2 * B) ^ α)) := by
  have hy : 0 ≤ (2 * B) ^ α := by positivity
  have hx : ∀ D : ℝ, 1 ≤ D → (2 * B * (2 * P / D)) ^ ρ ≤ (4 * B * P) ^ ρ := fun D hD => by
    refine Real.rpow_le_rpow (by positivity) ?_ hρ
    have : 2 * P / D ≤ 2 * P := div_le_self (by linarith) hD
    nlinarith
  have hx₁ := hx D₁ hD₁
  have hx₂ := hx D₂ hD₂
  have hu₁ : 0 ≤ 2 * P / D₁ + (2 * B) ^ α := by positivity
  have hu₂ : 0 ≤ 2 * P / D₂ + (2 * B) ^ α := by positivity
  have hs : √((Ct * (2 * B * (2 * P / D₁)) ^ ρ * (2 * P / D₁ + (2 * B) ^ α)) *
        (Ct * (2 * B * (2 * P / D₂)) ^ ρ * (2 * P / D₂ + (2 * B) ^ α))) ≤
      Ct * (4 * B * P) ^ ρ * √((2 * P / D₁ + (2 * B) ^ α) * (2 * P / D₂ + (2 * B) ^ α)) := by
    have e : (Ct * (2 * B * (2 * P / D₁)) ^ ρ * (2 * P / D₁ + (2 * B) ^ α)) *
        (Ct * (2 * B * (2 * P / D₂)) ^ ρ * (2 * P / D₂ + (2 * B) ^ α)) =
        (Ct ^ 2 * ((2 * B * (2 * P / D₁)) ^ ρ * (2 * B * (2 * P / D₂)) ^ ρ)) *
          ((2 * P / D₁ + (2 * B) ^ α) * (2 * P / D₂ + (2 * B) ^ α)) := by ring
    rw [e, Real.sqrt_mul (by positivity)]
    gcongr
    calc √(Ct ^ 2 * ((2 * B * (2 * P / D₁)) ^ ρ * (2 * B * (2 * P / D₂)) ^ ρ))
        ≤ √(Ct ^ 2 * ((4 * B * P) ^ ρ) ^ 2) := by
          gcongr
          rw [sq]
          exact mul_le_mul hx₁ hx₂ (by positivity) (by positivity)
      _ = Ct * (4 * B * P) ^ ρ := by
          rw [← mul_pow, Real.sqrt_sq (by positivity)]
  calc _ ≤ q * (Ct * (4 * B * P) ^ ρ *
        √((2 * P / D₁ + (2 * B) ^ α) * (2 * P / D₂ + (2 * B) ^ α))) := by gcongr
    _ = Ct * (4 * B * P) ^ ρ *
        (q * √((2 * P / D₁ + (2 * B) ^ α) * (2 * P / D₂ + (2 * B) ^ α))) := by ring
    _ ≤ _ := by
      gcongr
      exact mul_sqrt_le hq hm hA (by linarith) hy hD₁ hD₂ hqm hqA

lemma norm_le_of_mem_divisorBlock {D : ℝ} {d : Ideal 𝓔} (hd : d ∈ divisorBlock D) :
    D ≤ absNorm d ∧ (absNorm d : ℝ) < 2 * D := by
  classical
  exact (Finset.mem_filter.mp hd).2

/-- The outer indices `e ∣ s g`, `a₁ ∣ s` cost `O(N(g)^s)`. -/
lemma card_outer_le {Cτ s : ℝ} (hτ : ∀ n : Ideal 𝓔, n ≠ ⊥ →
    ((idealDivisors n).card : ℝ) ≤ Cτ * (absNorm n : ℝ) ^ s) {g : Ideal 𝓔}
    (hg : g ≠ ⊥) :
    ((idealDivisors (sixRad * g) ×ˢ idealDivisors sixRad).card : ℝ) ≤
      Cτ ^ 2 * ((absNorm sixRad : ℝ) ^ s) ^ 2 * (absNorm g : ℝ) ^ s := by
  rw [Finset.card_product, Nat.cast_mul]
  have h1 := hτ _ (mul_ne_zero sixRad_ne_bot hg)
  have h2 := hτ _ sixRad_ne_bot
  rw [map_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)] at h1
  have h0 : (0 : ℝ) ≤ (idealDivisors sixRad).card := by positivity
  have h0' : (0 : ℝ) ≤ (idealDivisors (sixRad * g)).card := by positivity
  calc _ ≤ (Cτ * ((absNorm sixRad : ℝ) ^ s * (absNorm g : ℝ) ^ s)) *
        (Cτ * (absNorm sixRad : ℝ) ^ s) := mul_le_mul h1 h2 h0 (h0'.trans h1)
    _ = _ := by ring

/-- The polynomial losses of one block: `(2P+1)^r N(g)^r (4BP)^r ≤ 4^r (2MN)^{3r}`. -/
lemma losses_le {r M N K B : ℝ} {g : Ideal 𝓔} (hr : 0 ≤ r) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hB : 1 ≤ B) (hBK : B ≤ K) (hKM : K ≤ M) (hP : 1 ≤ N / absNorm g) :
    (2 * (N / absNorm g) + 1) ^ r * (absNorm g : ℝ) ^ r * (4 * B * (N / absNorm g)) ^ r ≤
      4 ^ r * ((2 * M * N) ^ r) ^ 3 := by
  set P := N / absNorm g
  have hg0 : (0 : ℝ) < absNorm g := by
    by_contra h
    have : (absNorm g : ℝ) = 0 := le_antisymm (not_lt.mp h) (Nat.cast_nonneg _)
    simp [P, this] at hP; linarith
  have hg1 : (1 : ℝ) ≤ absNorm g := by
    have : 0 < absNorm g := by exact_mod_cast hg0
    exact_mod_cast this
  have hgP : absNorm g * P = N := mul_div_cancel₀ N hg0.ne'
  have hPN : P ≤ N := div_le_self (by linarith) hg1
  set Q := 2 * M * N
  have hQ : 0 ≤ Q := by positivity
  have e : 4 ^ r * (Q ^ r) ^ 3 = (4 * Q * Q * Q) ^ r := by
    rw [Real.mul_rpow (by positivity) hQ, Real.mul_rpow (by positivity) hQ,
      Real.mul_rpow (by norm_num) hQ]
    ring
  rw [e, ← Real.mul_rpow (by positivity) (by positivity),
    ← Real.mul_rpow (by positivity) (by positivity)]
  refine Real.rpow_le_rpow (by positivity) ?_ hr
  have hBM : B ≤ M := hBK.trans hKM
  have h1 : (2 * P + 1) * absNorm g * (4 * B * P) = (2 * P + 1) * (4 * B) * N := by
    rw [← hgP]; ring
  rw [h1]
  have h2 : (2 * P + 1) * (4 * B) * N ≤ (3 * N) * (4 * M) * N := by
    gcongr
    nlinarith
  have hQ1 : 2 * N ≤ Q := by nlinarith
  nlinarith [mul_le_mul hQ1 hQ1 (by positivity) hQ]

/-- Row 1 of the table: `q = z √M / (√E √B √D)` against `min(2 z (M/P) √D, z A/√D)` when
`D > V₀ S / 2`. -/
lemma errOne_weight {z M B P E S Dd : ℝ} (hz : 0 ≤ z) (hM : 0 < M) (hB : 1 ≤ B) (hP : 0 < P)
    (hE : 1 ≤ E) (hS : 1 ≤ S) (hD : 1 ≤ Dd)
    (hbr : 2 * (P * √E / √(B * M)) * S < 4 * Dd) :
    z * √M / (√E * √B) / Dd * √Dd ≤ 2 * z * M / P * √Dd ∧
      z * √M / (√E * √B) / Dd * √Dd ≤ z * √(M / B) / √Dd := by
  rw [Real.sqrt_div' _ (by linarith : (0 : ℝ) ≤ B), Real.sqrt_mul (by linarith)] at *
  have hMa : M = √M * √M := (Real.mul_self_sqrt hM.le).symm
  have hDd : Dd = √Dd * √Dd := (Real.mul_self_sqrt (by linarith)).symm
  set a := √M
  set b := √B
  set e := √E
  set d := √Dd
  have ha : 0 < a := Real.sqrt_pos.mpr hM
  have hb : 1 ≤ b := Real.one_le_sqrt.mpr hB
  have he : 1 ≤ e := Real.one_le_sqrt.mpr hE
  have hd : 1 ≤ d := Real.one_le_sqrt.mpr hD
  have hq : z * a / (e * b) / Dd * d = z * a / (e * b * d) := by
    rw [hDd]; field_simp
  have hbr' : P * e * S < 2 * Dd * (b * a) := by
    have h0 : 0 < b * a := by positivity
    have h1 : 2 * (P * e / (b * a)) * S = (2 * P * e * S) / (b * a) := by ring
    rw [h1, div_lt_iff₀ h0] at hbr
    linarith
  have hP' : P ≤ 2 * (d * d) * (b * a) := by
    have h1 : P ≤ P * e := le_mul_of_one_le_right hP.le he
    have h2 : P * e ≤ P * e * S := le_mul_of_one_le_right (by positivity) hS
    have : P ≤ P * e * S := h1.trans h2
    rw [← hDd]; linarith
  rw [hq]
  constructor
  · rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_mul_eq_mul_div, le_div_iff₀ hP]
    calc z * a * P ≤ z * a * (2 * (d * d) * (b * a)) := by gcongr
      _ = 2 * z * (a * a) * d * (1 * b * d) := by ring
      _ ≤ 2 * z * (a * a) * d * (e * b * d) := by gcongr
      _ = _ := by rw [← hMa]
  · calc z * a / (e * b * d) ≤ z * a / (1 * b * d) := by gcongr
      _ = z * (a / b) / d := by field_simp

/-! ### Summing the blocks -/

/-- The per-block estimate corresponding to [§4, (12)](../../../docs/gl-sieve/report.md#eq-12) for the error `E_{j+1}`, with the loss `S⁶` explicit. -/
def BlockErrorBound (α : ℝ) (W : 𝓢(ℝ, ℂ)) (j : Fin 5) : Prop :=
  ∀ ρ : ℝ, 0 < ρ → ∃ C ≥ (0 : ℝ), ∀ δ : ℝ, 0 < δ → ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N → 1 ≤ K →
    K ≤ M → ∀ (g : Ideal 𝓔) (u : QuadraticFamilyClass) (z : Ideal 𝓔 → ℂ), 1 ≤ N / absNorm g →
    ∀ i : ℕ, (2 : ℝ) ^ i ≤ K →
      ‖pairForm N g u z ((block W M N K δ g i).err j)‖ ≤
        C * (2 * M * N) ^ ρ * (2 * M * N) ^ (6 * δ) * localNormSq N g u z *
          (M + N / absNorm g + √(M / 2 ^ i) * ((2 : ℝ) ^ (i + 1)) ^ α)

lemma two_pow_le_of_lt_size {K : ℝ} (hK : 1 ≤ K) {i : ℕ} (hi : i < Nat.size ⌊K⌋₊) :
    (2 : ℝ) ^ i ≤ K :=
  (pow_le_pow_right₀ one_le_two (by omega)).trans (two_pow_size_floor_le hK)

/-- The [sum of the errors after (13)](../../../docs/gl-sieve/report.md#eq-13) follows from the per-block bounds. -/
theorem errorBound_of_blocks {α : ℝ} (hα : 1 / 2 < α) {W : 𝓢(ℝ, ℂ)}
    (h : ∀ j, BlockErrorBound α W j) : ErrorBound α W := by
  intro ρ hρ
  choose C hC0 hC using fun j => h j (ρ / 4) (by positivity)
  obtain ⟨Cs, hCs0, hCs⟩ := exists_size_floor_le (ε := ρ / 4) (by positivity)
  obtain ⟨Cb, hCb0, hCb⟩ := exists_sum_blocks_rpow_le (c := α - 1 / 2) (by linarith)
  set δ : ℝ := min (ρ / 24) (1 / 20)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ1 : δ < 1 / 10 := (min_le_right _ _).trans_lt (by norm_num)
  have hδρ : 6 * δ ≤ ρ / 4 := by
    have := min_le_left (ρ / 24) (1 / 20); linarith
  set C₀ := ∑ j, C j
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg fun j _ => hC0 j
  refine ⟨δ, hδ, hδ1, C₀ * (Cs + 2 ^ α * Cb), by positivity, ?_⟩
  intro M N K hM hN hK hKM g u z hP
  set Q := 2 * M * N
  have hQ : 1 ≤ Q := by nlinarith
  set P := N / absNorm g
  set Z := localNormSq N g u z
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hK0 : 0 < K := by linarith
  have hM0 : 0 ≤ M := by linarith
  -- the per-block bound with the losses merged into `Q^{ρ/2}`
  have hblk : ∀ i ∈ range (Nat.size ⌊K⌋₊), ∑ j : Fin 5,
      ‖pairForm N g u z ((block W M N K δ g i).err j)‖ ≤
        C₀ * Q ^ (ρ / 2) * Z * (M + P + 2 ^ α * √M * ((2 : ℝ) ^ i) ^ (α - 1 / 2)) := by
    intro i hi
    have hi' := two_pow_le_of_lt_size hK (Finset.mem_range.mp hi)
    have hpow : Q ^ (ρ / 4) * Q ^ (6 * δ) ≤ Q ^ (ρ / 2) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
    have hB : √(M / 2 ^ i) * ((2 : ℝ) ^ (i + 1)) ^ α =
        2 ^ α * √M * ((2 : ℝ) ^ i) ^ (α - 1 / 2) := by
      have h2 : (0 : ℝ) < 2 ^ i := by positivity
      rw [pow_succ, Real.mul_rpow h2.le (by norm_num), Real.sqrt_div' _ h2.le,
        Real.rpow_sub h2, Real.sqrt_eq_rpow ((2 : ℝ) ^ i)]
      have : (0 : ℝ) < ((2 : ℝ) ^ i) ^ (1 / 2 : ℝ) := by positivity
      field_simp
    rw [Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => (hC j δ hδ M N K hM hN hK hKM g u z hP i hi').trans ?_
    rw [hB]
    have hX : 0 ≤ M + P + 2 ^ α * √M * ((2 : ℝ) ^ i) ^ (α - 1 / 2) := by
      have : 0 ≤ P := by positivity
      positivity
    calc C j * Q ^ (ρ / 4) * Q ^ (6 * δ) * Z * _ = C j * (Q ^ (ρ / 4) * Q ^ (6 * δ)) * Z *
          (M + P + 2 ^ α * √M * ((2 : ℝ) ^ i) ^ (α - 1 / 2)) := by ring
      _ ≤ _ := by gcongr; exact hC0 j
  set n := Nat.size ⌊K⌋₊
  have hP0 : 0 ≤ P := by positivity
  have hsum : ∑ i ∈ range n, (M + P + 2 ^ α * √M * ((2 : ℝ) ^ i) ^ (α - 1 / 2)) ≤
      Cs * K ^ (ρ / 4) * (M + P) + 2 ^ α * √M * (Cb * K ^ (α - 1 / 2)) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ← Finset.mul_sum]
    gcongr
    · exact hCs K hK
    · exact hCb K hK
  have hKQ : K ^ (ρ / 4) ≤ Q ^ (ρ / 4) :=
    Real.rpow_le_rpow hK0.le (by nlinarith) (by positivity)
  have hQ1 : Q ^ (ρ / 2) * Q ^ (ρ / 4) ≤ Q ^ ρ := by
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  have hQ2 : Q ^ (ρ / 2) ≤ Q ^ ρ := Real.rpow_le_rpow_of_exponent_le hQ (by linarith)
  have hQ0 : 0 ≤ Q ^ (ρ / 2) := by positivity
  have hKa : 0 ≤ K ^ (α - 1 / 2) := by positivity
  have hKr : 0 ≤ K ^ (ρ / 4) := by positivity
  calc ∑ i ∈ range n, ∑ j : Fin 5, ‖pairForm N g u z ((block W M N K δ g i).err j)‖
      ≤ ∑ i ∈ range n,
          C₀ * Q ^ (ρ / 2) * Z * (M + P + 2 ^ α * √M * ((2 : ℝ) ^ i) ^ (α - 1 / 2)) :=
        Finset.sum_le_sum hblk
    _ = C₀ * Q ^ (ρ / 2) * Z *
          ∑ i ∈ range n, (M + P + 2 ^ α * √M * ((2 : ℝ) ^ i) ^ (α - 1 / 2)) := by
        rw [Finset.mul_sum]
    _ ≤ C₀ * Q ^ (ρ / 2) * Z *
          (Cs * K ^ (ρ / 4) * (M + P) + 2 ^ α * √M * (Cb * K ^ (α - 1 / 2))) := by
        gcongr
    _ ≤ C₀ * Z * (Cs * (Q ^ (ρ / 2) * Q ^ (ρ / 4)) * (M + P) +
          2 ^ α * Cb * Q ^ (ρ / 2) * (√M * K ^ (α - 1 / 2))) := by
        have : Q ^ (ρ / 2) * K ^ (ρ / 4) ≤ Q ^ (ρ / 2) * Q ^ (ρ / 4) := by gcongr
        nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ C₀ * Z * Cs * (M + P) by positivity)]
    _ ≤ C₀ * Z * (Cs * Q ^ ρ * (M + P) + 2 ^ α * Cb * Q ^ ρ * (√M * K ^ (α - 1 / 2))) := by
        gcongr
    _ ≤ C₀ * (Cs + 2 ^ α * Cb) * Q ^ ρ * Z * (M + P + √M * K ^ (α - 1 / 2)) := by
        have h1 : 0 ≤ √M * K ^ (α - 1 / 2) := by positivity
        have h2 : 0 ≤ C₀ * Z * Q ^ ρ := by positivity
        nlinarith [mul_nonneg h2 (mul_nonneg hCs0 h1), mul_nonneg h2 (mul_nonneg (by positivity :
          (0 : ℝ) ≤ 2 ^ α * Cb) (add_nonneg hM0 hP0))]

end Masullo.QRH.MeanSquare

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

lemma norm_invSqrtNorm_le {a : Ideal 𝓔} {X : ℝ} (hX : 0 < X) (ha : X ≤ absNorm a) :
    ‖invSqrtNorm a‖ ≤ (√X)⁻¹ := by
  rw [invSqrtNorm_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ (Real.sqrt_pos.mpr hX) (Real.sqrt_le_sqrt ha)

lemma norm_invNorm_le {a : Ideal 𝓔} {X : ℝ} (hX : 0 < X) (ha : X ≤ absNorm a) :
    ‖invNorm a‖ ≤ X⁻¹ := by
  rw [invNorm_apply, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  exact inv_anti₀ hX ha

lemma one_le_absNorm {a : Ideal 𝓔} (ha : a ≠ ⊥) : (1 : ℝ) ≤ absNorm a := by
  have : absNorm a ≠ 0 := by rwa [Ne, absNorm_eq_zero_iff]
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr this

/-- The common prefactor of `E₁` and `E₃`: `|z √M μ(e) N(e a₁ a₂)^{-1/2} / N d|`. -/
lemma norm_dualPrefactor_le (z : ℂ) {M B Dd : ℝ} (hB : 1 ≤ B) (hD : 1 ≤ Dd)
    {e a₁ a₂ d : Ideal 𝓔} (he : e ≠ ⊥) (ha₁ : a₁ ≠ ⊥) (ha₂ : B ≤ absNorm a₂)
    (hd : Dd ≤ absNorm d) :
    ‖z * (√M : ℝ) * (mu e * invSqrtNorm e) * invSqrtNorm a₁ * invSqrtNorm a₂ * invNorm d‖ ≤
      ‖z‖ * √M / (√(absNorm e : ℝ) * √B) / Dd := by
  have h1 := norm_invSqrtNorm_le (X := absNorm e) (by linarith [one_le_absNorm he]) le_rfl
  have h2 := norm_invSqrtNorm_le (X := 1) one_pos (one_le_absNorm ha₁)
  have h3 := norm_invSqrtNorm_le (by linarith) ha₂
  have h4 := norm_invNorm_le (by linarith) hd
  rw [Real.sqrt_one, inv_one] at h2
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hμ := norm_mu_le e
  calc ‖z‖ * √M * (‖mu e‖ * ‖invSqrtNorm e‖) * ‖invSqrtNorm a₁‖ * ‖invSqrtNorm a₂‖ *
        ‖invNorm d‖ ≤ ‖z‖ * √M * (1 * (√(absNorm e : ℝ))⁻¹) * 1 * (√B)⁻¹ * Dd⁻¹ := by
        gcongr
    _ = _ := by field_simp

/-- `E₁` (row 1 of the table). -/
theorem blockErrorBound_one (quad : DeloupTuraevTheorem1) {α : ℝ} (hα : 1 ≤ α)
    (hE : ShellExponent α) (W : 𝓢(ℝ, ℂ)) : BlockErrorBound α W 0 := by
  classical
  intro ρ hρ
  set r := ρ / 4
  have hr : 0 < r := by positivity
  obtain ⟨Ct, hCt, hT⟩ := transposedFullCutoff quad hα hE r hr
  set Lb : ℝ → ℝ → ℝ := fun X Y => Ct * (X * Y) ^ r * (Y + X ^ α)
  have hLb : IsCutoffBound Lb := fun X Y hX hY => ⟨by positivity, hT X Y hX hY⟩
  obtain ⟨C₁, hC₁0, hC₁⟩ := exists_pairForm_le_core hr
  obtain ⟨Cτ, hCτ0, hτ⟩ := card_idealDivisors_le hr
  set z₀ := zeroMode (dualWeight W)
  set s₀ : ℝ := ((absNorm sixRad : ℝ) ^ r) ^ 2
  refine ⟨C₁ * (Cτ ^ 2 * s₀) * 4 ^ r * Ct * (6 * ‖z₀‖), by positivity, ?_⟩
  intro δ hδ M N K hM hN hK hKM g u z hP i hi
  set D := block W M N K δ g i
  have hg0 : g ≠ ⊥ := by
    rintro rfl
    rw [absNorm_bot, Nat.cast_zero, div_zero] at hP
    linarith
  set P := N / absNorm g with hPdef
  set B : ℝ := 2 ^ i
  have hB : 1 ≤ B := one_le_pow₀ one_le_two
  have hM0 : 0 < M := by linarith
  have hP0 : 0 < P := by linarith
  have hQ : 1 ≤ 2 * M * N := by nlinarith
  have hS : 1 ≤ D.S := Real.one_le_rpow hQ hδ.le
  set O := idealDivisors (sixRad * g) ×ˢ idealDivisors sixRad
  set pred : ℝ → ℝ → Prop := fun V₀ n => 2 * V₀ * D.S < n
  set τ : Ideal 𝓔 × Ideal 𝓔 → Ideal 𝓔 → Ideal 𝓔 → ℂ :=
    fun o a d => D.dualTau pred (fun _ => z₀) ⊥ ⊥ o.1 o.2 a d
  set t : Ideal 𝓔 × Ideal 𝓔 → ℕ → ℕ → ℝ := fun o k l =>
    if 2 * D.dualV₀ o.1 * D.S < 4 * (2 ^ k * 2 ^ l) then
      ‖z₀‖ * √M / (√(absNorm o.1 : ℝ) * √B) / (2 ^ k * 2 ^ l) else 0
  set Wt : ℝ := Ct * (4 * B * P) ^ r *
    (3 * (2 * ‖z₀‖ * M / P * P) + 2 * (‖z₀‖ * √(M / B) * (2 * B) ^ α))
  have hWt : 0 ≤ Wt := by positivity
  have hrows : D.rows ⊆ sieveIdeals (span {72}) (2 * B) := fun a ha => (D.mem_rows ha).2.2.2
  have hO : ∀ o ∈ O, o.1 ≠ ⊥ ∧ o.2 ≠ ⊥ := fun o ho => by
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp ho
    exact ⟨ne_bot_of_mem_idealDivisors (mul_ne_zero sixRad_ne_bot hg0) h1,
      ne_bot_of_mem_idealDivisors sixRad_ne_bot h2⟩
  have hτb : ∀ o ∈ O, ∀ a ∈ D.rows, ∀ k l : ℕ, ∀ d₁ ∈ divisorBlock ((2 : ℝ) ^ k),
      ∀ d₂ ∈ divisorBlock ((2 : ℝ) ^ l), ‖τ o a (d₁ * d₂)‖ ≤ t o k l := by
    intro o ho a ha k l d₁ hd₁ d₂ hd₂
    obtain ⟨k1, k2⟩ := norm_le_of_mem_divisorBlock hd₁
    obtain ⟨l1, l2⟩ := norm_le_of_mem_divisorBlock hd₂
    have hn : (absNorm (d₁ * d₂) : ℝ) = absNorm d₁ * absNorm d₂ := by
      rw [map_mul, Nat.cast_mul]
    have hlo : (2 : ℝ) ^ k * 2 ^ l ≤ absNorm (d₁ * d₂) := by
      rw [hn]; exact mul_le_mul k1 l1 (by positivity) (by positivity)
    have hhi : (absNorm (d₁ * d₂) : ℝ) < 4 * (2 ^ k * 2 ^ l) := by
      rw [hn]; nlinarith [mul_lt_mul'' k2 l2 (by positivity) (by positivity)]
    simp only [τ, t, BlockData.dualTau]
    by_cases hp : pred (D.dualV₀ o.1) (absNorm (d₁ * d₂))
    · simp only [hp, hp.trans hhi, ↓reduceIte]
      exact norm_dualPrefactor_le z₀ hB (one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
        (one_le_pow₀ one_le_two)) (hO o ho).1 (hO o ho).2 (D.mem_rows ha).2.1 hlo
    · simp only [hp, ↓reduceIte, norm_zero]
      split_ifs <;> positivity
  have hWb : ∀ o ∈ O, ∀ k l : ℕ, (2 : ℝ) ^ k ≤ 2 * P → (2 : ℝ) ^ l ≤ 2 * P →
      t o k l * √((2 : ℝ) ^ k * 2 ^ l) *
        √(Lb (2 * B) (2 * P / 2 ^ k) * Lb (2 * B) (2 * P / 2 ^ l)) ≤ Wt := by
    intro o ho k l _ _
    simp only [t]
    split_ifs with hbr
    · have hD₁ : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
      have hD₂ : (1 : ℝ) ≤ 2 ^ l := one_le_pow₀ one_le_two
      obtain ⟨w1, w2⟩ := errOne_weight (norm_nonneg z₀) hM0 hB hP0 (one_le_absNorm (hO o ho).1)
        hS (one_le_mul_of_one_le_of_one_le hD₁ hD₂) hbr
      exact cutoff_weight_le hCt hr.le (by positivity) (by positivity) (by positivity) hB hP
        hD₁ hD₂ w1 w2
    · rw [zero_mul, zero_mul]; exact hWt
  have hκ : ∀ b c, b ∈ sieveShell P → c ∈ sieveShell P → IsCoprime b c →
      reducedCoeff N g u z b ≠ 0 → reducedCoeff N g u z c ≠ 0 →
      D.err 0 b c = ∑ o ∈ O, ∑ a ∈ D.rows,
        resid (generator (o.1 * o.2)) b * resid (generator (o.1 * o.2)) c *
          ((familyEntry a b * familyEntry a c) *
            ∑ d ∈ idealDivisors (b * c), mu d * τ o a d) := by
    intro b c _ _ hbc hb hc
    obtain ⟨hpair, -⟩ := isReducedPair_of_reducedCoeff hb hc hbc
    exact D.dualSum_mul_eq quad hM0 hg0 hpair pred (fun _ => z₀)
  have key := hC₁ Lb hLb B hB N g u z hP D.rows hrows O
    (fun o => resid (generator (o.1 * o.2))) (fun o => resid (generator (o.1 * o.2))) τ t
    (lam := 1) hWt (fun o _ b _ => ⟨norm_resid_le _ _, norm_resid_le _ _⟩) hτb hWb hκ
  refine key.trans ?_
  set Z := localNormSq N g u z
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set Q := 2 * M * N
  have hcard := card_outer_le hτ hg0
  have hloss := losses_le hr.le hM hN hB (hi : B ≤ K) hKM hP
  have hQ3 : ((Q ^ r) ^ 3 : ℝ) ≤ Q ^ ρ * Q ^ (6 * δ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    calc Q ^ (r * ((3 : ℕ) : ℝ)) ≤ Q ^ ρ := Real.rpow_le_rpow_of_exponent_le hQ (by
          simp only [r]; push_cast; linarith)
      _ ≤ Q ^ ρ * Q ^ (6 * δ) := le_mul_of_one_le_right (by positivity)
          (Real.one_le_rpow hQ (by positivity))
  have h2B : (2 * B) ^ α = ((2 : ℝ) ^ (i + 1)) ^ α := by rw [pow_succ, mul_comm]
  have hX : 3 * (2 * ‖z₀‖ * M / P * P) + 2 * (‖z₀‖ * √(M / B) * (2 * B) ^ α) ≤
      6 * ‖z₀‖ * (M + P + √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α) := by
    rw [div_mul_cancel₀ _ hP0.ne', h2B]
    nlinarith [mul_nonneg (norm_nonneg z₀) (show 0 ≤ √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α by
      positivity), mul_nonneg (norm_nonneg z₀) hP0.le]
  have hY : 0 ≤ M + P + √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α := by positivity
  calc C₁ * (2 * P + 1) ^ r * (O.card : ℝ) * Wt * 1 ^ 2 * Z
      ≤ C₁ * (2 * P + 1) ^ r * (Cτ ^ 2 * s₀ * (absNorm g : ℝ) ^ r) * (Ct * (4 * B * P) ^ r *
          (6 * ‖z₀‖ * (M + P + √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α))) * 1 ^ 2 * Z := by
        gcongr
        exact mul_le_mul_of_nonneg_left hX (by positivity)
    _ = C₁ * (Cτ ^ 2 * s₀) * Ct * (6 * ‖z₀‖) *
          ((2 * P + 1) ^ r * (absNorm g : ℝ) ^ r * (4 * B * P) ^ r) * Z *
          (M + P + √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α) := by ring
    _ ≤ C₁ * (Cτ ^ 2 * s₀) * Ct * (6 * ‖z₀‖) * (4 ^ r * (Q ^ ρ * Q ^ (6 * δ))) * Z *
          (M + P + √(M / B) * ((2 : ℝ) ^ (i + 1)) ^ α) := by
        have h := hloss.trans (mul_le_mul_of_nonneg_left hQ3 (by positivity))
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h (by positivity)) hZ) hY
    _ = _ := by ring

end Masullo.QRH.MeanSquare
