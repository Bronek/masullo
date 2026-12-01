import Masullo.QRH.MeanSquare.General.WeightedError

/-! # Finite error sums at one fixed gcd and row scale -/

noncomputable section

open Classical NumberField Ideal Finset

namespace Masullo.QRH.MeanSquare.General

variable {K : Type} [Field K] [NumberField K]
local notation "𝓘" => Ideal (𝓞 K)

/-- One row block and the full-cutoff sieve bounds for its reduced column lengths. -/
structure ErrorBlock (s : 𝓘) (H : 𝓘 → 𝓘 → ℂ) where
  B : ℝ
  P : ℝ
  posP : 0 < P
  rows : Finset 𝓘
  subset : rows ⊆ sieveIdeals s (2*B)
  lower : ∀ a ∈ rows, B ≤ absNorm a
  C : ℝ
  nonnegC : 0 ≤ C
  count : ∀ x : ℝ, 1 ≤ x → ((idealsLe K x).card : ℝ) ≤ C*x
  T : ℝ
  divisors : ∀ b ∈ shell s P, ((idealDivisors b).card : ℝ) ≤ T
  L : ℕ → ℝ
  cutoff : ∀ i ∈ range (Nat.size ⌊2*P⌋₊), 0 ≤ L i ∧
    SieveBound (sieveIdeals s (2*B)) (sieveIdeals s (2*P/2^i)) H (L i)

variable {s : Ideal (𝓞 K)} {H : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ}
namespace ErrorBlock

variable (Q : ErrorBlock s H)

def cost := (Nat.size ⌊2*Q.P⌋₊ : ℝ)^2 * (2*Q.C*Q.T^2)

def energy (v : 𝓘 → ℂ) : ℝ := ∑ b ∈ shell s Q.P, ‖v b‖^2

def scales := range (Nat.size ⌊2*Q.P⌋₊)

def geom (i j : ℕ) := √(Q.L i * Q.L j)

def divisorScale (i j : ℕ) := (2:ℝ)^i * 2^j

lemma cost_nonneg : 0 ≤ Q.cost := by unfold cost; have := Q.nonnegC; positivity

lemma energy_nonneg (v : 𝓘 → ℂ) : 0 ≤ Q.energy v := sum_nonneg fun _ _ => sq_nonneg _

/-- Divisor norm restrictions in the three rows of the finite-kernel table. -/
inductive DivisorRange
  | above (Y' : ℝ)
  | below (Y' : ℝ)
  | middle (Y Y' : ℝ)

def DivisorRange.contains : DivisorRange → ℝ → Prop
  | .above hi, x => hi < x
  | .below hi, x => x ≤ hi
  | .middle lo hi, x => lo < x ∧ x ≤ hi

/-- Necessary dyadic tests for `D ≤ N(d₁d₂) < 4D`, with `u=N(d₀)` on the direct side. -/
def DivisorRange.meets : DivisorRange → ℝ → ℝ → Prop
  | .above hi, u, D => hi < 4*u*D
  | .below hi, u, D => u*D ≤ hi
  | .middle lo hi, u, D => lo < 4*u*D ∧ u*D ≤ hi

lemma block_norms {i j : ℕ} {d e : 𝓘}
    (hd : d ∈ divisorBlock K (2^i)) (he : e ∈ divisorBlock K (2^j)) :
    divisorScale i j ≤ absNorm (d*e) ∧ (absNorm (d*e) : ℝ) < 4 * divisorScale i j := by
  obtain ⟨-, hd₁, hd₂⟩ := mem_filter.mp hd
  obtain ⟨-, he₁, he₂⟩ := mem_filter.mp he
  rw [map_mul, Nat.cast_mul]
  constructor
  · exact mul_le_mul hd₁ he₁ (by positivity) (by positivity)
  · calc _ < (2*2^i) * (2*2^j) := mul_lt_mul_of_nonneg_of_pos' hd₂.le he₂ (by positivity) (by positivity)
         _ = _ := by unfold divisorScale; ring

lemma DivisorRange.meets_of_contains (R : DivisorRange) {D u n : ℝ} (hu : 0 < u)
    (hn : D ≤ n ∧ n < 4*D) (hr : R.contains (u*n)) : R.meets u D := by
  have h₁ := mul_le_mul_of_nonneg_left hn.1 hu.le
  have h₂ := mul_lt_mul_of_pos_left hn.2 hu
  rw [show u*(4*D) = 4*u*D by ring] at h₂
  cases R with
  | above _ => exact lt_trans hr h₂
  | below _ => exact h₁.trans hr
  | middle _ _ => exact ⟨lt_trans hr.1 h₂, h₁.trans hr.2⟩

/-- The original pair sum after separating the two local signs. `q=1` supplies the
inverse divisor norm of an integral or secondary term. `q=0` is the dual constant. -/
def restricted (R : DivisorRange) (u : ℝ) (q : ℕ) (c : 𝓘 → 𝓘 → ℂ)
    (v v' : 𝓘 → ℂ) : ℂ :=
  ∑ a ∈ Q.rows, ∑ p ∈ coprimePairs s Q.P, v p.1 * v' p.2 * (H a p.1 * H a p.2) *
    ∑ d ∈ idealDivisors (p.1*p.2), mu d *
      (if R.contains (u*absNorm d) then c a d / (absNorm d : ℂ)^q else 0)

/-- Restricted divisor sum in [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4"). The majorant only runs over dyadic pairs
meeting the exact divisor range. In particular an empty range allows `W = 0`. -/
theorem restricted_le (hH : MultiplicativeEntries s H)
    (R : DivisorRange) {u : ℝ} (hu : 0 < u) (q : ℕ) (c : 𝓘 → 𝓘 → ℂ)
    (v v' : 𝓘 → ℂ) {A W : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hc : ∀ a ∈ Q.rows, ∀ d, R.contains (u*absNorm d) → ‖c a d‖ ≤ A)
    (hm : ∀ i ∈ Q.scales, ∀ j ∈ Q.scales, R.meets u (divisorScale i j) →
      √(divisorScale i j) / (divisorScale i j)^q * Q.geom i j ≤ W) :
    ‖Q.restricted R u q c v v'‖ ≤ Q.cost * A * W * √(Q.energy v) * √(Q.energy v') := by
  let t (i j : ℕ) := if R.meets u (divisorScale i j) then A / (divisorScale i j)^q else 0
  unfold restricted
  refine (norm_sum_le _ _).trans ?_
  refine (weightedError hH Q.nonnegC Q.count Q.posP.le Q.subset Q.divisors Q.L Q.cutoff
    v v' _ t (Wt := A*W) (mul_nonneg hA hW) ?_ ?_).trans_eq ?_
  · intro a ha i _ j _ d hd e he
    have hn := block_norms hd he
    have hD : 0 < divisorScale i j := by unfold divisorScale; positivity
    by_cases h : R.contains (u*absNorm (d*e))
    · simp only [ite_eq_left h, t, ite_eq_left (R.meets_of_contains hu hn h), norm_div, norm_pow, Complex.norm_natCast]
      exact div_le_div₀ hA (hc a ha _ h) (pow_pos hD q) (pow_le_pow_left₀ hD.le hn.1 _)
    · rw [ite_eq_right h, norm_zero]
      simp only [t]
      split_ifs <;> positivity
  · intro i hi j hj
    dsimp only [t]
    by_cases hr : R.meets u (divisorScale i j)
    · rw [ite_eq_left hr]
      calc _ = A * (√(divisorScale i j) / (divisorScale i j)^q * Q.geom i j) := by
            unfold divisorScale geom; ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (hm i hi j hj hr) hA
    · simp [hr, mul_nonneg hA hW]
  · unfold cost energy
    ring

lemma sqrt_div_scale {D : ℝ} (hD : 0 < D) : √D / D = (√D)⁻¹ := by
  rw [← Real.sq_sqrt hD.le, Real.sqrt_sq (Real.sqrt_nonneg _)]
  field_simp [Real.sqrt_ne_zero'.mpr hD]

lemma root_height_le {M x : ℝ} (hM : 0 ≤ M) (hx : 1 ≤ x) (hB : 0 < Q.B)
    {a : 𝓘} (ha : a ∈ Q.rows) : √(M/(x*absNorm a)) ≤ √(M/Q.B) := by
  apply Real.sqrt_le_sqrt
  apply div_le_div_of_nonneg_left hM hB
  exact (Q.lower a ha).trans (le_mul_of_one_le_left (Nat.cast_nonneg _) hx)

/-- The integral excess for one fixed `e,a₁` (E₁) or `d₀` (E₄).
Use `(u,E,x)=(1,N e,N a₁)` or `(N d₀,1,1)`, respectively. -/
theorem integralExcess_le (hH : MultiplicativeEntries s H) {M E u x : ℝ}
    (hM : 0 ≤ M) (hB : 0 < Q.B) (hu : 0 < u) (hE : 0 < E) (hx : 1 ≤ x)
    (hi : ℝ) (aW : ℂ) (v v' : 𝓘 → ℂ) {W : ℝ} (hW : 0 ≤ W)
    (hm : ∀ i ∈ Q.scales, ∀ j ∈ Q.scales, hi < 4*u*divisorScale i j →
      (√(divisorScale i j))⁻¹ * Q.geom i j ≤ W) :
    ‖Q.restricted (.above hi) u 1
        (fun a _ => aW * ((√(M/(x*absNorm a))/(u*√E) : ℝ) : ℂ)) v v'‖ ≤
      Q.cost * (‖aW‖ * (√(M/Q.B)/(u*√E))) * W * √(Q.energy v) * √(Q.energy v') := by
  apply Q.restricted_le hH _ hu _ _ _ _ (by positivity) hW
  · intro a ha d _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (Q.root_height_le hM hx hB ha)
      (by positivity)) (norm_nonneg _)
  · intro i hi' j hj h
    rw [pow_one, sqrt_div_scale (by unfold divisorScale; positivity)]
    exact hm i hi' j hj h

/-- Norm loss from `1/√N b` in each coefficient of the dual constant term. -/
lemma energy_invSqrt_le (w θ : 𝓘 → ℂ) (hθ : ∀ b ∈ shell s Q.P, ‖θ b‖ ≤ 1) :
    Q.energy (fun b => w b * θ b / (√(absNorm b : ℝ) : ℂ)) ≤ Q.energy w / Q.P := by
  unfold energy
  rw [Finset.sum_div]
  refine sum_le_sum fun b hb => ?_
  have hbp := ((mem_shell Q.posP.le).mp hb).1
  have hb₀ : 0 < (absNorm b : ℝ) := lt_trans Q.posP hbp
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    div_pow, Real.sq_sqrt hb₀.le]
  apply div_le_div₀ (sq_nonneg _) _ Q.posP hbp.le
  exact pow_le_pow_left₀ (by positivity)
    (mul_le_of_le_one_right (norm_nonneg _) (hθ b hb)) _

/-- E₂ for a fixed `e,a₁`, including the negative constant, both separated
uniformiser signs, the test `D ≤ Y'`, and the factor `M/(P E)`. -/
theorem dualConstant_le (hH : MultiplicativeEntries s H) {M E : ℝ} (hM : 0 ≤ M) (hE : 0 < E)
    (hi : ℝ) (c₁ : ℂ) (w θ θ' : 𝓘 → ℂ) (hθ : ∀ b ∈ shell s Q.P, ‖θ b‖ ≤ 1)
    (hθ' : ∀ b ∈ shell s Q.P, ‖θ' b‖ ≤ 1) {W : ℝ} (hW : 0 ≤ W)
    (hm : ∀ i ∈ Q.scales, ∀ j ∈ Q.scales, divisorScale i j ≤ hi →
      √(divisorScale i j) * Q.geom i j ≤ W) :
    ‖Q.restricted (.below hi) 1 0 (fun _ _ => -c₁ * ((M/E : ℝ) : ℂ))
      (fun b => w b * θ b / (√(absNorm b : ℝ) : ℂ))
      (fun c => star (w c) * θ' c / (√(absNorm c : ℝ) : ℂ))‖ ≤
      Q.cost * ‖c₁‖ * (M/(Q.P*E)) * W * Q.energy w := by
  let v := fun b => w b * θ b / (√(absNorm b : ℝ) : ℂ)
  let v' := fun c => star (w c) * θ' c / (√(absNorm c : ℝ) : ℂ)
  have h := Q.restricted_le hH (.below hi) zero_lt_one 0 (fun _ _ => -c₁ * ((M/E : ℝ) : ℂ))
    v v' (A := ‖c₁‖ * (M/E)) (by positivity) hW (fun _ _ _ _ => by
      rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]) (by
      intro i hi' j hj hr
      simpa using hm i hi' j hj (by simpa [DivisorRange.meets] using hr))
  have hv := Q.energy_invSqrt_le w θ hθ
  have hv' := Q.energy_invSqrt_le (fun c => star (w c)) θ' hθ'
  have he : Q.energy (fun c => star (w c)) = Q.energy w := by simp [energy]
  rw [he] at hv'
  have hcost := Q.cost_nonneg
  calc _ ≤ _ := h
       _ = Q.cost * (‖c₁‖ * (M/E)) * W * (√(Q.energy v) * √(Q.energy v')) := by ring
       _ ≤ Q.cost * (‖c₁‖ * (M/E)) * W * (√(Q.energy w/Q.P) * √(Q.energy w/Q.P)) := by
         gcongr
       _ = _ := by rw [← sq, Real.sq_sqrt (div_nonneg (Q.energy_nonneg w) Q.posP.le)]; ring

/-- E₅ for a fixed `d₀`. The hypothesis on `J₀` is only used at the actual
arguments of the secondary transform inside the middle range. -/
theorem directSecondary_le (hH : MultiplicativeEntries s H) {M u : ℝ} (hM : 0 ≤ M)
    (hB : 0 < Q.B) (hu : 0 < u) (lo hi : ℝ) (J : Finset 𝓘) (J₀ : ℝ → ℂ)
    (v v' : 𝓘 → ℂ) {A W : ℝ} (hA : 0 ≤ A) (hW : 0 ≤ W)
    (hJ : ∀ a ∈ Q.rows, ∀ d : 𝓘, lo < u*absNorm d → u*absNorm d ≤ hi → ∀ j ∈ J,
      ‖J₀ (√(M/absNorm a)*absNorm j/(u*absNorm d))‖ ≤ A)
    (hm : ∀ i ∈ Q.scales, ∀ j ∈ Q.scales, lo < 4*u*divisorScale i j →
      u*divisorScale i j ≤ hi → (√(divisorScale i j))⁻¹ * Q.geom i j ≤ W) :
    ‖Q.restricted (.middle lo hi) u 1 (fun a d => ((√(M/absNorm a)/u : ℝ) : ℂ) *
      ∑ j ∈ J, J₀ (√(M/absNorm a)*absNorm j/(u*absNorm d))) v v'‖ ≤
      Q.cost * (√(M/Q.B)/u * (J.card*A)) * W * √(Q.energy v) * √(Q.energy v') := by
  apply Q.restricted_le hH _ hu _ _ _ _ (by positivity) hW
  · intro a ha d hd
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    apply mul_le_mul _ _ (norm_nonneg _) (by positivity)
    · gcongr
      exact (Q.lower a ha)
    · calc _ ≤ _ := norm_sum_le _ _
           _ ≤ ∑ _j ∈ J, A := sum_le_sum (hJ a ha d hd.1 hd.2)
           _ = _ := by simp
  · intro i hi' j hj h
    rw [pow_one, sqrt_div_scale (by unfold divisorScale; positivity)]
    exact hm i hi' j hj h.1 h.2

end ErrorBlock
end Masullo.QRH.MeanSquare.General
