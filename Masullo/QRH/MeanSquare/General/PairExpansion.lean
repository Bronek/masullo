import Masullo.QRH.MeanSquare.General.HeadMain

/-! # The two integrals, five retained terms and accumulated tails in a kernel of [(9)](../../../../docs/gl-sieve/report.md#eq-9 "Report, §4") -/

noncomputable section
open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum
namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)

/-- Admissible truncation thresholds at every row of a head. -/
def HeadRanges (s : 𝓘) (X K Ξ L : ℝ) (Y Z : 𝓘 → 𝓘 → ℝ) : Prop :=
  ∀ d ∈ idealDivisors s, ∀ a ∈ sieveIdeals s K, let V := √(X/(absNorm (d*a) : ℝ))
    0 < V ∧ Y d a*Ξ ≤ V ∧ V*Ξ ≤ Z d a ∧ Ξ*Z d a ≤ L*V

/-- The completed integral with the signs of the finite errors inherited from [(8)](../../../../docs/gl-sieve/report.md#eq-8 "Report, §4"). -/
def retainedHead (W : ℝ → ℂ) (J : Bool → ℝ → ℂ) (s m f : 𝓘) (X K : ℝ)
    (Ψ : 𝓘 →*₀ ℂ) (i : Bool) (Y Z : 𝓘 → 𝓘 → ℝ) (L : ℝ) : ℂ :=
  let A := halfMoment k W
  let E := fun t => errorHead s m f X K Ψ t A (zeroResidue k W i) (J i) Y Z L
  integralHead s m f X K Ψ A - E (excessIndex i) - (if i then E .dualConstant else 0) + E (secondaryIndex i)

/-- The Möbius-weighted first Poisson prefactor, including the possibly zero
ideal value of the divisor e. -/
def firstCoeff (Ψ : 𝓘 →*₀ ℂ) (M F : ℝ) (e : 𝓘) : ℂ := mu e*Ψ e*(M/(absNorm e*√F) : ℝ)

variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S

/-- At a coprime equal-profile pair, the retained approximation to [(9)](../../../../docs/gl-sieve/report.md#eq-9 "Report, §4") is
T − T′ − E₁ − E₂ + E₃ + E₄ − E₅. The first tail and the two square truncation
tails are summed over their actual divisor and squarefree-factor ranges. -/
theorem kummerPairExpansion {W H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (fe : QuadraticHeckeSummation k W H) (summ : SquareWeightSummation k W H J)
    (ht : KummerTameConductor S x B.local) (ray : KummerRayRealisation x B π S) (n : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {b c m : 𝓘}, Squarefree b → Squarefree c → IsCoprime b c →
      IsCoprime (b*c) s₀ → b*c ≠ 1 → (∀ v ∈ S, kummerClass x b v = kummerClass x c v) →
      Squarefree m → IsCoprime m (b*c) → ∀ M K Ξ L : ℝ, 0 < M → 1 ≤ K → 1 ≤ Ξ →
      let F : ℝ := absNorm (b*c)
      let X := fun e : 𝓘 => (absNorm e : ℝ)*F/M
      let Ψ := kummerIdealCharacter x B π (b*c)
      let D := ((idealDivisors s₀).card : ℝ)*(sieveIdeals s₀ K).card*(C/Ξ^(n+1))
      ∀ (Y₀ Z₀ : 𝓘 → 𝓘 → ℝ) (Y₁ Z₁ : 𝓘 → 𝓘 → 𝓘 → ℝ),
      HeadRanges s₀ M K Ξ L Y₀ Z₀ →
      (∀ e ∈ idealDivisors m, X e ≤ K ∧ HeadRanges s₀ (X e) K Ξ L (Y₁ e) (Z₁ e)) →
      ‖largePart (squarefree_badRadical S) K
          (fun a => if IsCoprime a m then Ψ a * W (absNorm a/M) else 0) -
        ((∑ e ∈ idealDivisors m, firstCoeff Ψ M F e *
          retainedHead W J s₀ 1 (b*c) (X e) K Ψ true (Y₁ e) (Z₁ e) L) -
          retainedHead W J s₀ m (b*c) M K Ψ false Y₀ Z₀ L)‖ ≤
        (∑ e ∈ idealDivisors m, ‖firstCoeff Ψ M F e‖ *
          (D * (idealDivisors (b*c)).card + C*X e/(K/X e)^(n+1))) +
          D * (idealDivisors (m*(b*c))).card := by
  obtain ⟨C₀,h₀,dir⟩ := squareHead_expansion summ false n
  obtain ⟨C₁,h₁,dual⟩ := squareHead_expansion summ true n
  obtain ⟨C₂,h₂,tail⟩ := largePart_tail (k := k) (rapid_dualWeight summ) n
  let C := C₀+C₁+C₂
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro b c m hb hc hbc hg hn hcl hm hmf M K Ξ L hM hK hΞ F X Ψ D Y₀ Z₀ Y₁ Z₁ rd ru
  have hs := squarefree_mul_iff.mpr ⟨hbc.isRelPrime,hb,hc⟩
  have hnorm (a : 𝓘) : ‖Ψ a‖ ≤ 1 := by
    rcases kummerQuadratic x B π (b*c) a with h | h
    · change ‖kummerIdealCharacter x B π (b*c) a‖ ≤ 1
      simp [h]
    · rcases sq_eq_one_iff.mp h with h | h <;> change ‖kummerIdealCharacter x B π (b*c) a‖ ≤ 1 <;> simp [h]
  have cnt (q : 𝓘) (t : ℝ) (ht : t ≤ C) :
      ((idealDivisors s₀).card : ℝ) * (sieveIdeals s₀ K).card * ((idealDivisors q).card * (t/Ξ^(n+1))) ≤
        D * (idealDivisors q).card := by
    calc _ ≤ ((idealDivisors s₀).card : ℝ) * (sieveIdeals s₀ K).card * ((idealDivisors q).card * (C/Ξ^(n+1))) :=
           mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ht (by positivity))
             (Nat.cast_nonneg _)) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
         _ = _ := by dsimp [D]; ring
  have hdir := (dir s₀ m (b*c) Ψ hnorm (squarefree_mul_iff.mpr ⟨hmf.isRelPrime,hm,hs⟩)
    M K Ξ L Y₀ Z₀ hΞ rd).trans (cnt _ _ (by dsimp [C]; linarith))
  let U e := squareHead W H true Ψ (b*c) 1 s₀ (X e) K
  let T e := largePart (squarefree_badRadical S) K (fun j => Ψ j * H (absNorm j/X e))
  let U' e := retainedHead W J s₀ 1 (b*c) (X e) K Ψ true (Y₁ e) (Z₁ e) L
  let P := firstCoeff Ψ M F
  have hdu (e) (he : e ∈ idealDivisors m) :
      ‖(U e+T e)-U' e‖ ≤ D*(idealDivisors (b*c)).card + C*X e/(K/X e)^(n+1) := by
    have hsq := dual s₀ 1 (b*c) Ψ hnorm (by rwa [one_mul]) (X e) K Ξ L (Y₁ e) (Z₁ e) hΞ (ru e he).2
    rw [one_mul] at hsq
    have hE : 0 < (absNorm e : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr
      (ne_zero_of_dvd_ne_zero hm.ne_zero ((mem_idealDivisors hm.ne_zero).mp he)))
    have hF : 0 < F := by dsimp [F]; exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hs.ne_zero)
    have hX : 0 < X e := div_pos (mul_pos hE hF) hM
    rw [add_sub_right_comm]
    refine (norm_add_le ..).trans (add_le_add (hsq.trans (cnt _ _ (by dsimp [C]; linarith))) ?_)
    refine (tail (squarefree_badRadical S) K (X e) hK hX (ru e he).1 Ψ hnorm).trans ?_
    gcongr
    dsimp [C]; linarith
  have hsum : ‖(∑ e ∈ idealDivisors m, P e * (U e + T e)) - ∑ e ∈ idealDivisors m, P e*U' e‖ ≤
      ∑ e ∈ idealDivisors m, ‖P e‖*(D*(idealDivisors (b*c)).card + C*X e/(K/X e)^(n+1)) := by
    rw [← sum_sub_distrib]
    apply (norm_sum_le _ _).trans
    apply sum_le_sum
    intro e he
    rw [← mul_sub,norm_mul]
    exact mul_le_mul_of_nonneg_left (hdu e he) (norm_nonneg _)
  rw [kummerCutoffIdentity x B π S fe ht ray hb hc hbc hg hn hcl hm hM (zero_le_one.trans hK)]
  change ‖((_ - _) - (_ - _))‖ ≤ _
  rw [sub_sub_sub_comm]
  exact (norm_sub_le ..).trans (add_le_add hsum hdir)

end Masullo.QRH.MeanSquare.General
