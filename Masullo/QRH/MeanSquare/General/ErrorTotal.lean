import Masullo.QRH.MeanSquare.General.BlockGrowth
import Masullo.QRH.MeanSquare.General.BlockBounds

/-! # The five errors summed over all row blocks at one gcd -/

noncomputable section
open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum UniqueFactorizationMonoid

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S
local notation "β" => fun a b => goodIdealCharacter x B π b a

private lemma multiply_bounds {a b c d e f t z B C D E F Z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hf : 0 ≤ f) (ht : 0 ≤ t) (hz : 0 ≤ z)
    (bb : b ≤ B) (cc : c ≤ C) (dd : d^2 ≤ D^2) (ee : e^2 ≤ E^2) (ff : f ≤ F) (zz : z ≤ Z) :
    a*b*c*d^2*e^2*f*t*z ≤ a*B*C*D^2*E^2*F*t*Z := by
  have hB := hb.trans bb
  have hC := hc.trans cc
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left bb ha) cc hc (mul_nonneg ha hB)
  have h₂ := mul_le_mul h₁ dd (sq_nonneg _) (by positivity : 0 ≤ a*B*C)
  have h₃ := mul_le_mul h₂ ee (sq_nonneg _) (by positivity : 0 ≤ a*B*C*D^2)
  have h₄ := mul_le_mul h₃ ff hf (by positivity : 0 ≤ a*B*C*D^2*E^2)
  exact mul_le_mul (mul_le_mul_of_nonneg_right h₄ ht) zz hz (by positivity [hf.trans ff])

/-- Summing over B and absorbing the divisor counts, the number of dyadic
scales and the archimedean logarithm in [(12a)](../../../../docs/gl-sieve/report.md#eq-12a "Report, §4") costs at most R^(9η) Ξ³. -/
theorem kummerErrors_le {W H : ℝ → ℂ} {J : Bool → ℝ → ℂ} (summ : SquareWeightSummation k W H J)
    (ht : KummerTameConductor S x B.local) {α η Ct : ℝ} (hα : 1 ≤ α) (hη : 0 < η) (hCt : 0 ≤ Ct) :
    ∃ C ≥ (0:ℝ), ∀ {M P K Ξ R : ℝ} (hM : 0 < M) (hP : 1 ≤ P) (hK : 1 ≤ K) (hΞ : 1 ≤ Ξ),
      Ξ ≤ R → K ≤ R → 2*P ≤ R → ∀ {g : 𝓘} (hg : Squarefree g), (absNorm g : ℝ) ≤ R →
      ∀ (w : 𝓘 → ℂ), (∀ b ∈ shell s₀ P, w b ≠ 0 → IsCoprime g b) →
      (∀ b ∈ shell s₀ P, ∀ c ∈ shell s₀ P, w b ≠ 0 → w c ≠ 0 → ∀ v ∈ S, kummerClass x b v = kummerClass x c v) →
      ∀ (U : RowSieveBounds s₀ β P), (∀ j, U.L j = transposedL Ct η α (2^j) P) → ∀ i : FixedGcdError,
      let D := kummerRowData x B π S summ (zero_lt_one.trans_le hP) (zero_le_one.trans hK) U hg hM (zero_lt_one.trans_le hΞ) w
      ‖∑ j ∈ range (Nat.size ⌊K⌋₊), (D j).arithmeticError i (fun p => kummerIdealCharacter x B π (p.1*p.2))‖ ≤
        C*((R^η)^9*Ξ^3)*(M+P+√M*K^(α-1/2))*(∑ b ∈ shell s₀ P, ‖w b‖^2) := by
  obtain ⟨T,hT,divs⟩ := card_idealDivisors_le (k := k) hη
  obtain ⟨I,hI,size⟩ := card_dyadic_le hη
  let r := Fintype.card (InfinitePlace k)-1
  obtain ⟨L,hL,logp⟩ := logPower_le r hη
  obtain ⟨V,hV,sec⟩ := secondaryCount_le s₀ (squarefree_badRadical S).ne_zero
  let l := ErrorBlock.FixedGcdData.lambda (s := s₀)
  have hn : 1 ≤ (absNorm s₀ : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr (squarefree_badRadical S).ne_zero)
  have hl : 0 < l := by dsimp [l,ErrorBlock.FixedGcdData.lambda]; positivity
  let A₀ := max 0 (exists_card_idealsLe_le k).choose
  let J₀ := max ‖halfMoment k W‖ (max ‖zeroResidue k W true‖
    (max 1 ((1+Real.log 2/2)^2)*(summ.logBounds.choose*(1+Real.log (2/l))^r)))
  have hJ : 0 ≤ J₀ := (norm_nonneg _).trans (le_max_left ..)
  have hA₀ : 0 ≤ A₀ := le_max_left ..
  let h : ℝ := 2^(normalizedFactors s₀).toFinset.card
  have hh : 1 ≤ h := one_le_pow₀ (by norm_num)
  let T₀ := T*(absNorm s₀ : ℝ)^η
  let Z₀ := Ct*4^η*(4/l)*(3+2*(2:ℝ)^α)
  have hT₀ : 0 ≤ T₀ := by dsimp [T₀]; positivity
  have hZ₀ : 0 ≤ Z₀ := by dsimp [Z₀]; positivity
  let C := (2*A₀*J₀)*h*T₀*I^2*T^2*(1+V*L)*Z₀
  have hC : 0 ≤ C := by dsimp [C]; positivity [zero_le_one.trans hh,zero_le_one.trans hV]
  refine ⟨I*C,mul_nonneg hI hC,?_⟩
  intro M P K Ξ R hM hP hK hΞ hΞR hKR hPR g hg hgR w support profile U hU i D
  let F := R^η
  let Z := M+P+√M*K^(α-1/2)
  let energy := ∑ b ∈ shell s₀ P, ‖w b‖^2
  have hR := hΞ.trans hΞR
  have hF : 1 ≤ F := Real.one_le_rpow hR hη.le
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  have henergy : 0 ≤ energy := sum_nonneg fun _ _ => sq_nonneg _
  have hsg := mul_ne_zero (squarefree_badRadical S).ne_zero hg.ne_zero
  have hτ : ((idealDivisors (s₀*g)).card : ℝ) ≤ T₀*F := by
    apply (divs _ hsg).trans
    rw [map_mul,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    dsimp [T₀,F]; rw [mul_assoc]; gcongr
  have hsz {y : ℝ} (hy : 1 ≤ y) (hyR : y ≤ R) : (Nat.size ⌊y⌋₊ : ℝ) ≤ I*F := by
    calc _ ≤ ((Nat.size ⌊y⌋₊ + 1 : ℕ) : ℝ) := by norm_cast; omega
         _ ≤ I*y^η := size _ hy
         _ ≤ _ := by dsimp [F]; gcongr
  have htP : (((sieveIdeals s₀ (2*P)).sup (fun a => (idealDivisors a).card) : ℕ) : ℝ) ≤ T*F := by
    rw [← Nat.le_floor_iff (mul_nonneg hT (zero_le_one.trans hF))]
    apply Finset.sup_le
    intro a ha
    obtain ⟨hn,hs,-⟩ := (mem_cutoff (show 0 ≤ 2*P by linarith)).mp ha
    exact Nat.le_floor ((divs _ hs.ne_zero).trans (by dsimp [F]; gcongr; exact hn.trans hPR))
  have hsec : (if i.secondary then ((ErrorBlock.secondaryIndices k (secondaryCutoff s₀ Ξ)).card : ℝ)*
      (1+Real.log R)^r else 1) ≤ (1+V*L)*(Ξ^2*F) := by
    split_ifs
    · calc _ ≤ (V*Ξ^2)*(L*F) := mul_le_mul (sec _ hΞ) (logp _ hR)
              (pow_nonneg (by linarith [Real.log_nonneg hR]) _) (by positivity [zero_le_one.trans hV])
           _ ≤ _ := by nlinarith [show 0 ≤ Ξ^2*F by positivity]
    · exact one_le_mul_of_one_le_of_one_le (by nlinarith [mul_nonneg (zero_le_one.trans hV) hL])
        (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hΞ) hF)
  let U₀ := C*(F^8*Ξ^3)*Z*energy
  have one (j : ℕ) (hj : j ∈ range (Nat.size ⌊K⌋₊)) :
      ‖(D j).arithmeticError i (fun p => kummerIdealCharacter x B π (p.1*p.2))‖ ≤ U₀ := by
    have hA := dyadicScale_le (zero_le_one.trans hK) hj
    have hq := kummerBlockBound x B π S summ ht hP (zero_le_one.trans hK) hM hΞ hΞR hg w support profile
      hCt hη.le U hU j i
    have hz := blockScale_le (zero_le_one.trans hP) hM.le (show 0 < (2:ℝ)^j by positivity) hA (hA.trans hKR)
      (show P ≤ R by linarith) hCt (zero_le_one.trans hΞ) hη.le hα hl i.dual
    have hh' : (if i.dual then h else 1) ≤ h := by split_ifs <;> first | exact le_rfl | exact hh
    apply hq.trans
    change (2*A₀*J₀)*(if i.dual then h else 1)*_*_*_*_*energy*_ ≤ _
    calc _ ≤ (2*A₀*J₀)*h*(T₀*F)*(I*F)^2*(T*F)^2*((1+V*L)*(Ξ^2*F))*energy*(Z₀*(F^2*Ξ)*Z) := by
               apply multiply_bounds (by positivity) (by split_ifs <;> positivity [zero_le_one.trans hh])
                 (Nat.cast_nonneg _) _ henergy _ hh' hτ
                 (pow_le_pow_left₀ (Nat.cast_nonneg _) (hsz (by linarith) hPR) 2)
                 (pow_le_pow_left₀ (Nat.cast_nonneg _) htP 2) hsec hz
               · split_ifs
                 · exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (add_nonneg zero_le_one (Real.log_nonneg hR)) _)
                 · exact zero_le_one
               · have hh₀ : 0 ≤ (if i.dual then M else P) := by split_ifs <;> linarith
                 positivity [hA₀,zero_le_one.trans hP,hl.le]
         _ = _ := by dsimp [U₀,C]; ring
  calc _ ≤ ∑ _j ∈ range (Nat.size ⌊K⌋₊), U₀ := (norm_sum_le _ _).trans (sum_le_sum one)
       _ ≤ _ := by
         rw [sum_const,nsmul_eq_mul,card_range]
         calc _ ≤ (I*F)*U₀ := mul_le_mul_of_nonneg_right (hsz hK hKR) (by dsimp [U₀]; positivity)
              _ = _ := by dsimp [U₀,F,Z,energy]; ring

end Masullo.QRH.MeanSquare.General
