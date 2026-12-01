import Masullo.QRH.MeanSquare.General.SecondaryKernel

/-! # The five finite errors at fixed gcd, in separated form [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4") -/

noncomputable section

open Classical NumberField Ideal Finset

namespace Masullo.QRH.MeanSquare.General

inductive FixedGcdError
  | dualExcess | dualConstant | dualSecondary | directExcess | directSecondary
  deriving DecidableEq

namespace FixedGcdError

def dual : FixedGcdError → Bool
  | .dualExcess | .dualConstant | .dualSecondary => true
  | _ => false

def secondary : FixedGcdError → Bool
  | .dualSecondary | .directSecondary => true
  | _ => false

end FixedGcdError

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
variable {s : Ideal (𝓞 k)} {H : Ideal (𝓞 k) → Ideal (𝓞 k) → ℂ}

namespace ErrorBlock

variable (Q : ErrorBlock s H)

/-- Restriction to the direct rows prime to the common gcd. -/
def directRows (g : 𝓘) : ErrorBlock s H :=
  { Q with rows := Q.rows.filter (IsCoprime · g)
           subset := (filter_subset _ _).trans Q.subset
           lower := fun a ha => Q.lower a (mem_filter.mp ha).1 }

@[simp] lemma cost_directRows (g : 𝓘) : (Q.directRows g).cost = Q.cost := rfl

@[simp] lemma energy_directRows (g : 𝓘) (w : 𝓘 → ℂ) : (Q.directRows g).energy w = Q.energy w := rfl

/-- Parameters and weights common to the five terms of one row block. -/
structure FixedGcdData (Q : ErrorBlock s H) where
  g : 𝓘
  goodG : Squarefree g
  goodS : Squarefree s
  M : ℝ
  posM : 0 < M
  posB : 0 < Q.B
  Ξ : ℝ
  posΞ : 0 < Ξ
  Lsec : ℝ
  aW : ℂ
  c₁ : ℂ
  J₀ : ℝ → ℂ
  J₁ : ℝ → ℂ
  r : ℕ
  C : ℝ
  nonnegC : 0 ≤ C
  directBound : LogKernelBound J₀ r C
  dualBound : LogKernelBound J₁ r C
  w : 𝓘 → ℂ
  θ : 𝓘 → 𝓘 → ℂ
  phase : ∀ h b, ‖θ h b‖ ≤ 1

namespace FixedGcdData

variable {Q} (D : FixedGcdData Q)

def lambda := (√(2*(absNorm s : ℝ)))⁻¹

def scale (i : FixedGcdError) (e : 𝓘) :=
  if i.dual then Q.P*√((absNorm e : ℝ)/(Q.B*D.M)) else √(D.M/Q.B)

def lowerCut (i : FixedGcdError) (e : 𝓘) := lambda (s := s) * D.scale i e / D.Ξ

def upperCut (i : FixedGcdError) (e : 𝓘) := 2*D.scale i e*D.Ξ

def region (i : FixedGcdError) (e : 𝓘) : DivisorRange :=
  match i with
  | .dualExcess | .directExcess => .above (D.upperCut i e)
  | .dualConstant => .below (D.upperCut i e)
  | .dualSecondary | .directSecondary => .middle (D.lowerCut i e) (D.upperCut i e)

def outerScale (i : FixedGcdError) (e : 𝓘) : ℝ :=
  match i with
  | .dualExcess | .dualSecondary => √(D.M/Q.B) / √(absNorm e : ℝ)
  | .dualConstant => D.M / (Q.P*absNorm e)
  | .directExcess | .directSecondary => √(D.M/Q.B) / absNorm e

/-- `ω_i` of the table preceding [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4"). -/
def weight (i : FixedGcdError) (e : 𝓘) (u v : ℕ) : ℝ :=
  D.outerScale i e * (if i = .dualConstant then √(divisorScale u v) else (√(divisorScale u v))⁻¹)

def logLoss := (1+max 0 (-Real.log (lambda (s := s)/(2*D.Ξ))))^D.r

/-- The transform and half-moment constants, retaining the count of secondary ideals. -/
def kernelCost (i : FixedGcdError) : ℝ :=
  match i with
  | .dualExcess | .directExcess => ‖D.aW‖
  | .dualConstant => ‖D.c₁‖
  | .dualSecondary => (secondaryIndices k D.Lsec).card * (1+Real.log 2/2)^2 * (D.C*D.logLoss)
  | .directSecondary => (secondaryIndices k D.Lsec).card * (D.C*D.logLoss)

def firstDivisors (i : FixedGcdError) : Finset 𝓘 := if i.dual then idealDivisors s else {1}

def v (e a₁ : 𝓘) (b : 𝓘) := D.w b * D.θ (e*a₁) b

def v' (e a₁ : 𝓘) (b : 𝓘) := star (D.w b) * D.θ (e*a₁) b

/-- After [(2)](../../../../docs/gl-sieve/report.md#eq-2 "Report, §2") and divisor allocation, `e` denotes the dual divisor of `sg` or the direct
divisor `d₀`. The latter carries its own Möbius sign outside the remaining divisor sum. -/
def piece (i : FixedGcdError) (e a₁ : 𝓘) : ℂ :=
  let E := (absNorm e : ℝ)
  let x := (absNorm a₁ : ℝ)
  let R := D.region i e
  let js := secondaryIndices k D.Lsec
  match i with
  | .dualExcess => Q.restricted R 1 1
      (fun a _ => D.aW * ((√(D.M/(x*absNorm a))/√E : ℝ) : ℂ)) (D.v e a₁) (D.v' e a₁)
  | .dualConstant => Q.restricted R 1 0 (fun _ _ => -D.c₁ * ((D.M/E : ℝ) : ℂ))
      (fun b => D.v e a₁ b / (√(absNorm b : ℝ) : ℂ))
      (fun b => D.v' e a₁ b / (√(absNorm b : ℝ) : ℂ))
  | .dualSecondary => ∑ j ∈ js, Q.coupled R
      (fun a _ => ((√(D.M/(x*absNorm a))/√E : ℝ) : ℂ))
      (fun a d y => D.J₁ (Real.exp (Real.log (Q.secondaryScale D.M E x a d j)+y)))
      (D.v e a₁) (D.v' e a₁)
  | .directExcess => (Q.directRows D.g).restricted R E 1
      (fun a _ => D.aW * ((√(D.M/absNorm a)/E : ℝ) : ℂ)) D.w (fun b => star (D.w b))
  | .directSecondary => (Q.directRows D.g).restricted R E 1
      (fun a d => ((√(D.M/absNorm a)/E : ℝ) : ℂ) *
        ∑ j ∈ js, D.J₀ (√(D.M/absNorm a)*absNorm j/(E*absNorm d)))
      D.w (fun b => star (D.w b))

/-- All outer fixed-gcd choices, including the Möbius sign. -/
def error (i : FixedGcdError) : ℂ :=
  ∑ e ∈ idealDivisors (s*D.g), ∑ a₁ ∈ firstDivisors (s := s) i, mu e * D.piece i e a₁

private lemma one_le_norm {b : 𝓘} (hb : b ≠ 0) : 1 ≤ (absNorm b : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr hb)

lemma energy_phase (w θ : 𝓘 → ℂ) (hθ : ∀ b, ‖θ b‖ ≤ 1) :
    Q.energy (fun b => w b * θ b) ≤ Q.energy w :=
  sum_le_sum fun b _ => pow_le_pow_left₀ (norm_nonneg _) (by
    rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hθ b)) _

private lemma roots_le {v v' w : 𝓘 → ℂ} (h : Q.energy v ≤ Q.energy w)
    (h' : Q.energy v' ≤ Q.energy w) :
    √(Q.energy v) * √(Q.energy v') ≤ Q.energy w := by
  rw [← Real.sq_sqrt (Q.energy_nonneg w), sq]
  exact mul_le_mul (Real.sqrt_le_sqrt h) (Real.sqrt_le_sqrt h') (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

private lemma direct_arg_lower {M B S u j a d Ξ : ℝ} (hM : 0 < M) (hB : 0 < B)
    (hS : 1 ≤ S) (hj : 1 ≤ j) (ha : 0 < a) (haB : a ≤ 2*B)
    (hd : 0 < u*d) (hΞ : 0 < Ξ) (hhi : u*d ≤ 2*√(M/B)*Ξ) :
    (√(2*S))⁻¹/(2*Ξ) ≤ √(M/a)*j/(u*d) := by
  rw [le_div_iff₀ hd]
  calc _ ≤ (√(2*S))⁻¹/(2*Ξ) * (2*√(M/B)*Ξ) := by gcongr
       _ = √(M/B)/√(2*S) := by field_simp
       _ ≤ √(M/a) := by
         rw [← Real.sqrt_div (by positivity : 0 ≤ M/B), div_div]
         exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hM.le ha (by nlinarith [mul_le_mul_of_nonneg_left hS hB.le]))
       _ ≤ _ := le_mul_of_one_le_right (Real.sqrt_nonneg _) hj

/-- The scalar estimate at one outer divisor and one squarefree bad-prime part. -/
theorem piece_le (hH : MultiplicativeEntries s H) (i : FixedGcdError) {e a₁ : 𝓘}
    (he : e ∈ idealDivisors (s*D.g)) (ha₁ : a₁ ∈ firstDivisors (s := s) i)
    {W : ℝ} (hW : 0 ≤ W) (hm : ∀ m ∈ Q.scales, ∀ n ∈ Q.scales,
      (D.region i e).meets (if i.dual then 1 else absNorm e) (divisorScale m n) →
      D.weight i e m n * Q.geom m n ≤ W) :
    ‖D.piece i e a₁‖ ≤ Q.cost * D.kernelCost i * W * Q.energy D.w := by
  have hsg := mul_ne_zero D.goodS.ne_zero D.goodG.ne_zero
  have he0 := ne_zero_of_dvd_ne_zero hsg ((mem_idealDivisors hsg).mp he)
  have hE : 0 < (absNorm e : ℝ) := lt_of_lt_of_le zero_lt_one (one_le_norm he0)
  have hS := one_le_norm D.goodS.ne_zero
  have hM := D.posM
  have hB := D.posB
  have hP := Q.posP
  have hΞ := D.posΞ
  have hC := D.nonnegC
  have hcost := Q.cost_nonneg
  have hA : 0 < D.outerScale i e := by cases i <;> dsimp [outerScale] <;> positivity
  let W' := W / D.outerScale i e
  have hW' : 0 ≤ W' := div_nonneg hW hA.le
  have hcancel : D.outerScale i e * W' = W := by dsimp [W']; field_simp
  have hm' m (h₁ : m ∈ Q.scales) n (h₂ : n ∈ Q.scales)
      (hr : (D.region i e).meets (if i.dual then 1 else absNorm e) (divisorScale m n)) :
      (if i = .dualConstant then √(divisorScale m n) else (√(divisorScale m n))⁻¹) * Q.geom m n ≤ W' := by
    apply (le_div_iff₀ hA).mpr
    simpa only [weight, mul_assoc, mul_comm, mul_left_comm] using hm m h₁ n h₂ hr
  have hv := energy_phase (Q := Q) D.w _ (D.phase (e*a₁))
  have hv' := energy_phase (Q := Q) (fun b => star (D.w b)) _ (D.phase (e*a₁))
  have hstar : Q.energy (fun b => star (D.w b)) = Q.energy D.w := by simp [energy]
  rw [hstar] at hv'
  have hroots : √(Q.energy (D.v e a₁)) * √(Q.energy (D.v' e a₁)) ≤ Q.energy D.w := roots_le hv hv'
  have sdiv (hh : a₁ ∈ idealDivisors s) : 1 ≤ (absNorm a₁ : ℝ) ∧ (absNorm a₁ : ℝ) ≤ absNorm s := by
    have hd := (mem_idealDivisors D.goodS.ne_zero).mp hh
    refine ⟨one_le_norm (ne_zero_of_dvd_ne_zero D.goodS.ne_zero hd), ?_⟩
    exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr D.goodS.ne_zero))
      (map_dvd absNorm hd)
  have hconj : √(Q.energy D.w) * √(Q.energy (fun b => star (D.w b))) = Q.energy D.w := by
    rw [hstar, ← sq, Real.sq_sqrt (Q.energy_nonneg _)]
  have hΛ : 0 < lambda (s := s) := by dsimp [lambda]; positivity
  cases i with
  | dualExcess =>
    have h := Q.integralExcess_le hH hM.le hB zero_lt_one hE (sdiv ha₁).1
      (D.upperCut .dualExcess e) D.aW (D.v e a₁) (D.v' e a₁) hW' (fun m hm n hn hr =>
        hm' m hm n hn hr)
    simp only [one_mul] at h
    refine h.trans ?_
    change _ ≤ Q.cost * ‖D.aW‖ * W * Q.energy D.w
    rw [← hcancel]
    dsimp only [outerScale]
    calc _ = (Q.cost * ‖D.aW‖ * (√(D.M/Q.B)/√(absNorm e : ℝ) * W')) *
               (√(Q.energy (D.v e a₁)) * √(Q.energy (D.v' e a₁))) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left hroots (by positivity)
  | dualConstant =>
    have h := Q.dualConstant_le hH hM.le hE (D.upperCut .dualConstant e) D.c₁ D.w _ _
      (fun b _ => D.phase (e*a₁) b) (fun b _ => D.phase (e*a₁) b) hW' (fun m hm n hn hr =>
        hm' m hm n hn (by simpa [region, DivisorRange.meets, FixedGcdError.dual] using hr))
    refine h.trans_eq ?_
    rw [← hcancel]
    dsimp only [kernelCost, outerScale]
    ring
  | dualSecondary =>
    have h := Q.dualSecondary_le hH hM hB hE (sdiv ha₁).1 (sdiv ha₁).2 hΞ hC D.J₁
      D.dualBound (D.lowerCut .dualSecondary e) D.Lsec
      (by unfold lowerCut scale; dsimp [FixedGcdError.dual]; positivity)
      (D.v e a₁) (D.v' e a₁) hW' (fun m hm n hn hl hh =>
        hm' m hm n hn (by simpa [region, DivisorRange.meets, upperCut, scale, FixedGcdError.dual] using And.intro hl hh))
    refine h.trans ?_
    rw [← hcancel]
    let A := (secondaryIndices k D.Lsec).card * (1+Real.log 2/2)^2 * (D.C*D.logLoss)
    have hlog : 0 ≤ D.logLoss := by dsimp [logLoss]; positivity
    have hA₀ : 0 ≤ A := by dsimp [A]; positivity
    change _ ≤ Q.cost * A * (√(D.M/Q.B)/√(absNorm e : ℝ)*W') * Q.energy D.w
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hroots
      (show 0 ≤ Q.cost * A * (√(D.M/Q.B)/√(absNorm e : ℝ)*W') by positivity))
    dsimp [A, logLoss, lambda]
    ring
  | directExcess =>
    have h := (Q.directRows D.g).integralExcess_le hH hM.le hB hE zero_lt_one le_rfl
      (D.upperCut .directExcess e) D.aW D.w (fun b => star (D.w b)) hW' (fun m hm n hn hr => hm' m hm n hn hr)
    simp only [Real.sqrt_one, mul_one, one_mul] at h
    refine h.trans_eq ?_
    rw [← hcancel]
    simp only [cost_directRows, energy_directRows, kernelCost, outerScale, show (Q.directRows D.g).B = Q.B from rfl]
    linear_combination Q.cost * ‖D.aW‖ * (√(D.M/Q.B)/(absNorm e : ℝ)*W') * hconj
  | directSecondary =>
    have h := (Q.directRows D.g).directSecondary_le hH hM.le hB hE
      (D.lowerCut .directSecondary e) (D.upperCut .directSecondary e) (secondaryIndices k D.Lsec)
      D.J₀ D.w (fun b => star (D.w b)) (A := D.C*D.logLoss) (by unfold logLoss; positivity)
      hW' (by
        intro a ha d hlo hhi j hj
        have hQ := (mem_filter.mp ha).1
        have haB := ((mem_cutoff (by positivity)).mp (Q.subset hQ)).1
        have hNa := hB.trans_le (Q.lower _ hQ)
        have h0 : 0 ≤ D.lowerCut .directSecondary e := by
          unfold lowerCut scale
          dsimp [FixedGcdError.dual]
          positivity
        have h := direct_arg_lower hM hB hS (one_le_norm (mem_erase.mp hj).1) hNa haB
          (h0.trans_lt hlo) hΞ hhi
        have harg := div_pos hΛ (by positivity : 0 < 2*D.Ξ)
        have hz := Real.log_le_log harg h
        have hv := (D.directBound.shift hC hz).2.1
        simpa only [add_zero, Real.exp_log (harg.trans_le h), logLoss] using hv)
      (fun m hm n hn hl hh => hm' m hm n hn ⟨hl, hh⟩)
    refine h.trans_eq ?_
    rw [← hcancel]
    simp only [cost_directRows, energy_directRows, kernelCost, outerScale, show (Q.directRows D.g).B = Q.B from rfl]
    linear_combination Q.cost * (√(D.M/Q.B)/(absNorm e : ℝ)) *
      ((secondaryIndices k D.Lsec).card * (D.C*D.logLoss)) * W' * hconj

/-- [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4") for the five separated finite errors. The dyadic maximum is expressed
by an arbitrary nonnegative majorant on its exact range; zero works for an empty
range. The two finite cardinalities count the outer divisor and bad-prime part. -/
theorem fixedGcdErrors_le (hH : MultiplicativeEntries s H) (i : FixedGcdError)
    {W : ℝ} (hW : 0 ≤ W) (hm : ∀ e ∈ idealDivisors (s*D.g), ∀ m ∈ Q.scales, ∀ n ∈ Q.scales,
      (D.region i e).meets (if i.dual then 1 else absNorm e) (divisorScale m n) →
      D.weight i e m n * Q.geom m n ≤ W) :
    ‖D.error i‖ ≤ (idealDivisors (s*D.g)).card * (firstDivisors (s := s) i).card *
      (Q.cost * D.kernelCost i * W * Q.energy D.w) := by
  unfold error
  calc _ ≤ ∑ e ∈ idealDivisors (s*D.g), ∑ a₁ ∈ firstDivisors (s := s) i, ‖mu e * D.piece i e a₁‖ :=
         (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
       _ ≤ ∑ _e ∈ idealDivisors (s*D.g), ∑ _a₁ ∈ firstDivisors (s := s) i,
           Q.cost * D.kernelCost i * W * Q.energy D.w := by
         refine sum_le_sum fun e he => sum_le_sum fun a ha => ?_
         rw [norm_mul]
         exact (mul_le_of_le_one_left (norm_nonneg _) (norm_mu_le e)).trans
           (D.piece_le hH i he ha hW (hm e he))
       _ = _ := by simp [mul_assoc]

include D in
/-- The two squarefree-part counts in [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4"). -/
lemma card_firstDivisors (i : FixedGcdError) :
    (firstDivisors (s := s) i).card =
      if i.dual then 2^(UniqueFactorizationMonoid.normalizedFactors s).toFinset.card else 1 := by
  unfold firstDivisors
  split <;> simp [card_idealDivisors_of_squarefree D.goodS]

lemma logLoss_le {R : ℝ} (hR : 1 ≤ R) (hΞR : D.Ξ ≤ R) :
    D.logLoss ≤ (1+Real.log (2/lambda (s := s)))^D.r * (1+Real.log R)^D.r := by
  have hs := one_le_norm D.goodS.ne_zero
  have hl : 0 < lambda (s := s) := by dsimp [lambda]; positivity
  have hl₁ : lambda (s := s) ≤ 1 := by
    apply inv_le_one_of_one_le₀
    rw [Real.one_le_sqrt]
    linarith
  have hlog : 0 ≤ Real.log (2/lambda (s := s)) := Real.log_nonneg ((one_le_div hl).mpr (by linarith))
  have hlogR := Real.log_nonneg hR
  have he : -Real.log (lambda (s := s)/(2*D.Ξ)) = Real.log (2/lambda (s := s)) + Real.log D.Ξ := by
    rw [Real.log_div hl.ne' (mul_ne_zero (by norm_num) D.posΞ.ne'), Real.log_mul (by norm_num) D.posΞ.ne',
      Real.log_div (by norm_num) hl.ne']
    ring
  unfold logLoss
  rw [← mul_pow, he]
  apply pow_le_pow_left₀ (by positivity)
  have hsum : max 0 (Real.log (2/lambda (s := s))+Real.log D.Ξ) ≤
      Real.log (2/lambda (s := s))+Real.log R :=
    max_le (add_nonneg hlog hlogR) (add_le_add_right (Real.log_le_log D.posΞ hΞR) _)
  nlinarith [mul_nonneg hlog hlogR]

/-- Scale-independent factor for the two half-moments and the two secondary transforms. -/
def kernelConstant := max ‖D.aW‖ (max ‖D.c₁‖
  (max 1 ((1+Real.log 2/2)^2) * (D.C * (1+Real.log (2/lambda (s := s)))^D.r)))

def secondaryLoss (i : FixedGcdError) (R : ℝ) : ℝ :=
  if i.secondary then (secondaryIndices k D.Lsec).card * (1+Real.log R)^D.r else 1

lemma kernelCost_le (i : FixedGcdError) {R : ℝ} (hR : 1 ≤ R) (hΞR : D.Ξ ≤ R) :
    D.kernelCost i ≤ D.kernelConstant * D.secondaryLoss i R := by
  have hC := D.nonnegC
  have hlog := Real.log_nonneg hR
  have hk₁ : ‖D.aW‖ ≤ D.kernelConstant := le_max_left _ _
  have hk₂ : ‖D.c₁‖ ≤ D.kernelConstant := le_trans (le_max_left _ _) (le_max_right _ _)
  let k₀ := D.C*(1+Real.log (2/lambda (s := s)))^D.r
  let b := (1+Real.log 2/2)^2
  have hs := one_le_norm D.goodS.ne_zero
  have hl₁ : lambda (s := s) ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr (by linarith))
  have hl₀ : 0 < lambda (s := s) := by dsimp [lambda]; positivity
  have hlogLambda := Real.log_nonneg ((one_le_div hl₀).mpr (by linarith : lambda (s := s) ≤ 2))
  have hk₀ : 0 ≤ k₀ := by dsimp [k₀]; positivity
  have hk₃ : max 1 b * k₀ ≤ D.kernelConstant := le_trans (le_max_right _ _) (le_max_right _ _)
  have hb₀ : 0 ≤ b := sq_nonneg _
  have hs₁ : D.C * D.logLoss ≤ k₀ * (1+Real.log R)^D.r := by
    rw [show k₀ * (1+Real.log R)^D.r = D.C * ((1+Real.log (2/lambda (s := s)))^D.r * (1+Real.log R)^D.r) by dsimp only [k₀]; ring]
    exact mul_le_mul_of_nonneg_left (D.logLoss_le hR hΞR) hC
  cases i with
  | dualExcess | directExcess => simpa [kernelCost, secondaryLoss, FixedGcdError.secondary] using hk₁
  | dualConstant => simpa [kernelCost, secondaryLoss, FixedGcdError.secondary] using hk₂
  | dualSecondary =>
    change (secondaryIndices k D.Lsec).card * b * (D.C * D.logLoss) ≤
      D.kernelConstant * ((secondaryIndices k D.Lsec).card * (1+Real.log R)^D.r)
    calc _ ≤ (secondaryIndices k D.Lsec).card * b * (k₀ * (1+Real.log R)^D.r) := by gcongr
         _ = (b*k₀) * ((secondaryIndices k D.Lsec).card * (1+Real.log R)^D.r) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_max_right _ _) hk₀).trans hk₃) (by positivity)
  | directSecondary =>
    change (secondaryIndices k D.Lsec).card * (D.C * D.logLoss) ≤
      D.kernelConstant * ((secondaryIndices k D.Lsec).card * (1+Real.log R)^D.r)
    calc _ ≤ (secondaryIndices k D.Lsec).card * (k₀ * (1+Real.log R)^D.r) := by gcongr
         _ = (1*k₀) * ((secondaryIndices k D.Lsec).card * (1+Real.log R)^D.r) := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_right (le_max_left _ _) hk₀).trans hk₃) (by positivity)

/-- The simultaneous fixed-gcd estimate [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4") with all five weights and range tests,
the secondary ideal count and the power of `1+log R`. The only occurrence of the
matrix norm is its geometric mean in the maximum majorised by `W`. -/
theorem fixedGcdEstimate (hH : MultiplicativeEntries s H) (i : FixedGcdError)
    {R W : ℝ} (hR : 1 ≤ R) (hΞR : D.Ξ ≤ R) (hW : 0 ≤ W)
    (hm : ∀ e ∈ idealDivisors (s*D.g), ∀ m ∈ Q.scales, ∀ n ∈ Q.scales,
      (D.region i e).meets (if i.dual then 1 else absNorm e) (divisorScale m n) →
      D.weight i e m n * Q.geom m n ≤ W) :
    ‖D.error i‖ ≤ (2*Q.C*D.kernelConstant) *
      (if i.dual then (2:ℝ)^(UniqueFactorizationMonoid.normalizedFactors s).toFinset.card else 1) *
      (idealDivisors (s*D.g)).card * (Nat.size ⌊2*Q.P⌋₊ : ℝ)^2 * Q.T^2 *
      D.secondaryLoss i R * Q.energy D.w * W := by
  have hcost := Q.cost_nonneg
  have hene := Q.energy_nonneg D.w
  refine (D.fixedGcdErrors_le hH i hW hm).trans ?_
  calc _ ≤ (idealDivisors (s*D.g)).card * (firstDivisors (s := s) i).card *
           (Q.cost * (D.kernelConstant * D.secondaryLoss i R) * W * Q.energy D.w) := by
             gcongr
             exact D.kernelCost_le i hR hΞR
       _ = _ := by
         rw [D.card_firstDivisors i]
         dsimp only [cost]
         split <;> push_cast <;> ring

end FixedGcdData
end ErrorBlock
end Masullo.QRH.MeanSquare.General
