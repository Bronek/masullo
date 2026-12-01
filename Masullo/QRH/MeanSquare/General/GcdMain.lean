import Masullo.QRH.MeanSquare.General.GcdExpansion
import Masullo.QRH.MeanSquare.General.MainBound

/-! # The signed estimate for the two main terms of the Kummer fixed-gcd sum -/

noncomputable section
open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum UniqueFactorizationMonoid

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)

/-- Both half-moments cancel on the common range. Only the rows crossing K
survive, with the character and inverse square root at the same ideal hde. -/
theorem pairIntegral_eq_remainder {s g f : 𝓘} (hs : Squarefree s) (hg : Squarefree g) (hf : Squarefree f)
    (hgs : IsCoprime g s) (hgf : IsCoprime (s*g) f) (Ψ : 𝓘 →*₀ ℂ)
    (hΨ : ∀ q ∈ (normalizedFactors s).toFinset, Ψ q^2 = 1)
    (hΨ' : ∀ q ∈ (normalizedFactors g).toFinset, Ψ q^2 = 1)
    {M K : ℝ} (hM : 0 < M) (hK : 0 ≤ K) (A : ℂ) :
    pairIntegral s g f M K Ψ A = -(A*eulerPhi s*eulerPhi f) *
      ∑ d ∈ idealDivisors g, ∑ e ∈ idealDivisors g,
        ∑ h ∈ (sieveIdeals s K).filter (fun h => IsCoprime h g ∧ K < (absNorm (h*d) : ℝ)),
          mu e * ((√M/√(absNorm (h*d*e) : ℝ) : ℝ) : ℂ) * Ψ (h*d*e) := by
  unfold pairIntegral firstCoeff
  rw [integralHead_difference hs hg hf hgs hgf Ψ hΨ hM hK A,bracket_eq hg hgs K hK Ψ hΨ']
  simp only [sum_mul,mul_sum,mul_neg,neg_mul,sum_neg_distrib]
  apply congrArg Neg.neg
  apply sum_congr rfl
  intro d _
  rw [sum_comm (t := idealDivisors g)]
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro h _
  have hchar : halfChar Ψ e * halfChar Ψ d * halfChar Ψ h = halfChar Ψ (h*d*e) := by
    simp only [map_mul]; ring
  rw [halfChar_apply Ψ (h*d*e),invSqrtNorm_apply,Complex.ofReal_inv] at hchar
  push_cast
  linear_combination mu e * A * eulerPhi s * eulerPhi f * (√M : ℂ) * hchar

variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S
local notation "β" => fun a b => goodIdealCharacter x B π b a

/-- The bound for the actual pair integrals in [(9)](../../../../docs/gl-sieve/report.md#eq-9 "Report, §4"), before using the divisor
bound and the transposed cutoff [(13)](../../../../docs/gl-sieve/report.md#eq-13 "Report, §5"). -/
theorem sum_pairIntegral_le (ht : KummerTameConductor S x B.local)
    {g : 𝓘} (hg : Squarefree g) (hgs : IsCoprime g s₀) {P M K L T : ℝ}
    (hP : 0 ≤ P) (hM : 0 < M) (hK : 0 < K) (hL : 0 ≤ L)
    (bound : SieveBound (sieveIdeals s₀ K) (sieveIdeals s₀ (2*P)) β L)
    (hT : ∀ b ∈ shell s₀ P, ((idealDivisors b).card : ℝ) ≤ T) (w : 𝓘 → ℂ)
    (support : ∀ b ∈ shell s₀ P, w b ≠ 0 → IsCoprime g b)
    (profile : ∀ b ∈ shell s₀ P, ∀ c ∈ shell s₀ P, w b ≠ 0 → w c ≠ 0 → ∀ v ∈ S, kummerClass x b v = kummerClass x c v)
    (A : ℂ) :
    ‖∑ p ∈ coprimePairs s₀ P, w p.1*star (w p.2)*pairIntegral s₀ g (p.1*p.2) M K
        (kummerIdealCharacter x B π (p.1*p.2)) A‖ ≤
      ‖A*eulerPhi s₀‖ * (((idealDivisors g).card : ℝ)^2*(√(M/K)*L*T*∑ b ∈ shell s₀ P, ‖w b‖^2)) := by
  let θ (y b : 𝓘) := if Squarefree b then eulerPhi b*β y b else 0
  have hθ (y b : 𝓘) : ‖θ y b‖ ≤ 1 := by
    dsimp only [θ]
    split_ifs with hb
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (norm_eulerPhi_le hb)).trans ((goodIdealCharacter_entries x B π s₀).norm_le _ _)
    · simp
  let rows d := (sieveIdeals s₀ K).filter (fun h => IsCoprime h g ∧ K < (absNorm (h*d) : ℝ))
  let t (d e h : 𝓘) := mu e*((√M/√(absNorm (h*d*e) : ℝ) : ℝ) : ℂ)
  let Z (y h : 𝓘) (p : 𝓘 × 𝓘) := ((w p.1 * θ y p.1)*β h p.1)*((star (w p.2)*θ y p.2)*β h p.2)
  let ps := coprimePairs s₀ P
  let outer (p : 𝓘 × 𝓘) := w p.1*star (w p.2)*pairIntegral s₀ g (p.1*p.2) M K
    (kummerIdealCharacter x B π (p.1*p.2)) A
  have eq (p : 𝓘 × 𝓘) (hp : p ∈ ps) : outer p = -(A*eulerPhi s₀) *
      ∑ d ∈ idealDivisors g, ∑ e ∈ idealDivisors g, ∑ h ∈ rows d, t d e h * Z (d*e) h p := by
    by_cases hwb : w p.1 = 0
    · simp [outer,Z,hwb]
    by_cases hwc : w p.2 = 0
    · simp [outer,Z,hwc]
    obtain ⟨hp,co⟩ := mem_filter.mp hp
    obtain ⟨hb,hc⟩ := mem_product.mp hp
    obtain ⟨-,-,bs,bg⟩ := (mem_shell hP).mp hb
    obtain ⟨-,-,cs,cg⟩ := (mem_shell hP).mp hc
    have hf := squarefree_mul_iff.mpr ⟨co.isRelPrime,bs,cs⟩
    have gf := (support _ hb hwb).mul_right (support _ hc hwc)
    have sf := bg.symm.mul_right cg.symm
    have pv := kummerProductValue x B π S ht bs cs co (bg.mul_left cg) (profile _ hb _ hc hwb hwc)
    have sqv (d : 𝓘) (hd : IsCoprime d (p.1*p.2)) (q) (hq : q ∈ (normalizedFactors d).toFinset) :
        kummerIdealCharacter x B π (p.1*p.2) q^2 = 1 := by
      have hq' := Multiset.mem_toFinset.mp hq
      have hn := (prime_of_normalized_factor q hq').ne_zero
      have cop := hd.of_isCoprime_of_dvd_left (dvd_of_mem_normalizedFactors hq')
      rw [pv,mul_pow,goodIdealCharacter_square x B π _ _ hn,goodIdealCharacter_square x B π _ _ hn,
        ite_eq_left cop.of_mul_right_left,ite_eq_left cop.of_mul_right_right,mul_one]
    dsimp only [outer]
    rw [pairIntegral_eq_remainder (squarefree_badRadical S) hg hf hgs (sf.mul_left gf) _
      (sqv _ sf) (sqv _ gf) hM hK.le,eulerPhi_mul bs cs co]
    simp only [mul_sum]
    apply sum_congr rfl
    intro d _
    apply sum_congr rfl
    intro e _
    apply sum_congr rfl
    intro h _
    rw [pv]
    simp only [θ,t,Z,bs,cs,↓reduceIte,map_mul]
    ring
  have rearr : (∑ p ∈ ps, outer p) = -(A*eulerPhi s₀) *
      ∑ d ∈ idealDivisors g, ∑ e ∈ idealDivisors g, ∑ h ∈ rows d, t d e h * ∑ p ∈ ps, Z (d*e) h p := by
    rw [sum_congr rfl eq,← mul_sum]
    congr 1
    simp_rw [mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
    apply sum_congr rfl
    intro e _
    rw [sum_comm]
  change ‖∑ p ∈ ps, outer p‖ ≤ _
  rw [rearr,norm_mul,norm_neg]
  exact mul_le_mul_of_nonneg_left (mainRemainder_le hP hK hM.le hL g hg.ne_zero bound hT θ hθ w) (norm_nonneg _)

end Masullo.QRH.MeanSquare.General
