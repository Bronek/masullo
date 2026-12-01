import Masullo.QRH.MeanSquare.General.GcdTail
import Masullo.QRH.MeanSquare.General.ErrorTotal
import Masullo.QRH.MeanSquare.General.MainTotal

/-! # The fixed-gcd bound [(15)](../../../../docs/gl-sieve/report.md#eq-15 "Report, §5") above the first dual tail threshold -/

noncomputable section
open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S
local notation "β" => fun a b => goodIdealCharacter x B π b a

private lemma signedErrors_le (E : FixedGcdError → ℂ) {V : ℝ} (h : ∀ i, ‖E i‖ ≤ V) :
    ‖signedErrors E‖ ≤ 5*V := by
  unfold signedErrors
  calc _ ≤ ((‖-E .dualExcess‖+‖E .dualConstant‖+‖E .dualSecondary‖)+‖E .directExcess‖)+‖E .directSecondary‖ := by
             apply (norm_sub_le ..).trans
             gcongr
             apply (norm_add_le ..).trans
             gcongr
             apply (norm_add_le ..).trans
             gcongr
             exact norm_sub_le ..
       _ ≤ _ := by rw [norm_neg]; linarith [h .dualExcess,h .dualConstant,h .dualSecondary,h .directExcess,h .directSecondary]

/-- In the range P,K ≥ 1 and R above a constant depending on ν and the bad
set, [(9)](../../../../docs/gl-sieve/report.md#eq-9 "Report, §4"), [(12)](../../../../docs/gl-sieve/report.md#eq-12 "Report, §4") and [(14)](../../../../docs/gl-sieve/report.md#eq-14 "Report, §5") imply [(15)](../../../../docs/gl-sieve/report.md#eq-15 "Report, §5") with a constant uniform in M,N,K,g,u,z. -/
theorem fixedGcd_large {W H : ℝ → ℂ} {J : Bool → ℝ → ℂ}
    (fe : QuadraticHeckeSummation k W H) (summ : SquareWeightSummation k W H J)
    (ht : KummerTameConductor S x B.local) (ray : KummerRayRealisation x B π S)
    (recip : KummerReciprocity x B π S) {α : ℝ} (hα : 1 ≤ α) (hE : ShellExponent s₀ β α)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ R₀ C : ℝ, 0 ≤ C ∧ ∀ {M N K : ℝ}, 1 ≤ M → 1 ≤ N → 1 ≤ K → R₀ ≤ 2*M*N →
      N^2/M*(M*N)^ν ≤ K → K ≤ M → ∀ {g : 𝓘}, g ∈ shellDivisors s₀ N →
      let P := N/(absNorm g : ℝ)
      1 ≤ P → ∀ (u : (v : S) → Units.ModPow (v.val.adicCompletion k) 2) (z : 𝓘 → ℂ),
      let w := reducedCoeff s₀ N (kummerProfile x S) g u z
      ‖fixedGcdSum x B π S W M N K g u z‖ ≤ C*(2*M*N)^ρ*
        (M+P+√M*K^(α-1/2)+P*√(M/K))*(∑ b ∈ shell s₀ P, ‖w b‖^2) := by
  let η := min (ρ/12) (1/2)
  have hη : 0 < η := lt_min (by positivity) (by norm_num)
  let t := min η (ν/2)
  have ht₀ : 0 < t := lt_min hη (by positivity)
  obtain ⟨n,order⟩ := exists_tailOrder ht₀ 6
  obtain ⟨R₀,window⟩ := dualTail_window s₀ ht₀ (show 2*t ≤ ν by linarith [min_le_right η (ν/2)])
  obtain ⟨C₀,hC₀,expansion⟩ := fixedGcdExpansion x B π S fe summ ht ray n
  obtain ⟨Ct,hCt,cut⟩ := exists_rowSieveBounds x B π S recip hα hE hη
  obtain ⟨Ce,hCe,err⟩ := kummerErrors_le x B π S summ ht hα hη hCt
  obtain ⟨Cm,hCm,main⟩ := kummerMain_le x B π S ht recip hα hE hη (halfMoment k W)
  obtain ⟨A,hA,tail⟩ := pairTail_le s₀ hC₀
  obtain ⟨I,cnt⟩ := exists_card_idealsLe_le k
  have hI : 0 ≤ I := by simpa using (Nat.cast_nonneg _).trans (cnt 1 le_rfl)
  refine ⟨R₀,A*I+Cm+5*Ce,by positivity,?_⟩
  intro M N K hM hN hK hR₀ low high g hgs P hP u z w
  let R := 2*M*N
  let F := R^η
  have hM₀ := zero_lt_one.trans_le hM
  have hN₀ := zero_lt_one.trans_le hN
  have hP₀ := zero_lt_one.trans_le hP
  have hK₀ := zero_lt_one.trans_le hK
  have hMR : M ≤ R := by dsimp [R]; nlinarith [le_mul_of_one_le_right hM₀.le hN]
  have hR := hM.trans hMR
  have hRpos := zero_lt_one.trans_le hR
  have hg := shellDivisor_good hN₀.le hgs
  have hG : 1 ≤ (absNorm g : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr hg.1.ne_zero)
  have hNR : 2*N ≤ R := by dsimp [R]; nlinarith [le_mul_of_one_le_left hN₀.le hM]
  have hPR : 2*P ≤ R := (mul_le_mul_of_nonneg_left (div_le_self hN₀.le hG) (by norm_num : (0:ℝ) ≤ 2)).trans hNR
  have hF : 1 ≤ F := Real.one_le_rpow hR hη.le
  have hFR : F ≤ R := Real.rpow_le_self_of_one_le hR ((min_le_right ..).trans (by norm_num : (1/2:ℝ) ≤ 1))
  have power (a : ℕ) (ha : a ≤ 12) : F^a ≤ R^ρ := by
    rw [show F^a = R^(η*(a:ℝ)) by dsimp [F]; rw [Real.rpow_mul hRpos.le,Real.rpow_natCast]]
    apply Real.rpow_le_rpow_of_exponent_le hR
    have ha' : (a:ℝ) ≤ 12 := by exact_mod_cast ha
    nlinarith [mul_le_mul_of_nonneg_left ha' hη.le,min_le_left (ρ/12) (1/2:ℝ)]
  let energy := ∑ b ∈ shell s₀ P, ‖w b‖^2
  let Z := M+P+√M*K^(α-1/2)+P*√(M/K)
  let V := R^ρ*Z*energy
  have hen : 0 ≤ energy := sum_nonneg fun _ _ => sq_nonneg _
  have hZ₁ : 1 ≤ Z := by dsimp [Z]; nlinarith [show 0 ≤ √M*K^(α-1/2) by positivity,show 0 ≤ P*√(M/K) by positivity]
  have hV : energy ≤ V := le_mul_of_one_le_left hen (one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hR hρ.le) hZ₁)
  let ps := coprimePairs s₀ P
  let Ψ (p : 𝓘 × 𝓘) := kummerIdealCharacter x B π (p.1*p.2)
  let c (p : 𝓘 × 𝓘) := w p.1*star (w p.2)
  obtain ⟨U,hU⟩ := cut P hP
  let D := kummerRowData x B π S summ hP₀ hK₀.le U hg.1 hM₀ (zero_lt_one.trans_le hF) w
  let E (i : FixedGcdError) := ∑ j ∈ range (Nat.size ⌊K⌋₊), (D j).arithmeticError i (fun p => Ψ p)
  let Zm := ∑ p ∈ ps, c p*pairIntegral s₀ g (p.1*p.2) M K (Ψ p) (halfMoment k W)
  have support b (_ : b ∈ shell s₀ P) (hb : w b ≠ 0) := (reduced_support x S hN₀.le hb).1
  have profile b (hb : b ∈ shell s₀ P) c (hc : c ∈ shell s₀ P) (hw : w b ≠ 0) (hw' : w c ≠ 0) :=
    reduced_profile x S hN₀.le hg.1.ne_zero ((mem_shell hP₀.le).mp hb).2.2.1.ne_zero ((mem_shell hP₀.le).mp hc).2.2.1.ne_zero hw hw'
  have hE' (i) : ‖E i‖ ≤ Ce*V := by
    apply (err hM₀ hP hK hF hFR (high.trans hMR) hPR hg.1 (hg.2.2.trans hNR) w support profile U hU i).trans
    change Ce*(F^9*F^3)*(M+P+√M*K^(α-1/2))*energy ≤ Ce*V
    rw [← pow_add]
    calc _ ≤ Ce*R^ρ*Z*energy := by gcongr; exacts [power 12 le_rfl,le_add_of_nonneg_right (by positivity)]
         _ = _ := by dsimp [V]; ring
  have hZm : ‖Zm‖ ≤ Cm*V := by
    apply (main hM₀ hP hK (high.trans hMR) hPR hg.1 hg.2.1 (hg.2.2.trans hNR) w support profile).trans
    change Cm*F^5*(P*√(M/K)+√M*K^(α-1/2))*energy ≤ Cm*V
    calc _ ≤ Cm*R^ρ*Z*energy := by gcongr; exacts [power 5 (by decide),by dsimp [Z]; linarith]
         _ = _ := by dsimp [V]; ring
  let X (p : 𝓘 × 𝓘) (e : 𝓘) := (absNorm e : ℝ)*absNorm (p.1*p.2)/M
  have hm := mul_ne_zero (squarefree_badRadical S).ne_zero hg.1.ne_zero
  have hX (p) (hp : p ∈ ps) (e) (he : e ∈ idealDivisors (s₀*g)) : 0 < X p e := by
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
    have hn := mul_ne_zero ((mem_shell hP₀.le).mp ha).2.2.1.ne_zero ((mem_shell hP₀.le).mp hb).2.2.1.ne_zero
    have he₀ := ne_zero_of_dvd_ne_zero hm ((mem_idealDivisors hm).mp he)
    exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr he₀)))
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hn)))) hM₀
  have window' p (hp : p ∈ ps) e (he : e ∈ idealDivisors (s₀*g)) := window hM hN hR₀ low hgs p hp e he
  have htail p (hp : p ∈ ps) : pairTail s₀ (s₀*g) (p.1*p.2) M K F C₀ n (Ψ p) ≤ A/R := by
    obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp hp).1
    have hn := mul_ne_zero ((mem_shell hP₀.le).mp ha).2.2.1.ne_zero ((mem_shell hP₀.le).mp hb).2.2.1.ne_zero
    have hΨ (e : 𝓘) : ‖Ψ p e‖ ≤ 1 := by
      rcases kummerQuadratic x B π (p.1*p.2) e with h | h
      · change ‖kummerIdealCharacter x B π _ e‖ ≤ 1; simp [h]
      · rcases sq_eq_one_iff.mp h with h | h <;> change ‖kummerIdealCharacter x B π _ e‖ ≤ 1 <;> simp [h]
    apply tail _ hΨ hm hn hR hM hMR hK (high.trans hMR)
    · rw [map_mul,Nat.cast_mul]; exact mul_le_mul_of_nonneg_left (hg.2.2.trans hNR) (Nat.cast_nonneg _)
    · exact (shellProduct_bounds hP₀.le hp).2.trans (pow_le_pow_left₀ (by positivity) hPR _)
    · exact order hR (Real.rpow_le_rpow_of_exponent_le hR (min_le_left ..))
    · intro e he
      exact order hR ((le_div_iff₀ (hX _ hp _ he)).mpr (window' _ hp _ he))
  have hex := expansion hM₀ hN₀.le hK hF hgs hP U u z (fun p hp e he =>
    (le_mul_of_one_le_left (hX _ hp _ he).le (Real.one_le_rpow hR ht₀.le)).trans (window' _ hp _ he))
  have hcols : ((shell s₀ P).card : ℝ) ≤ I*(2*P) := (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
    (card_cutoff_le cnt s₀ (show 1 ≤ 2*P by linarith))
  have htotal : ‖fixedGcdSum x B π S W M N K g u z - (Zm+signedErrors E)‖ ≤ A*I*V := by
    apply hex.trans
    calc _ ≤ ∑ p ∈ ps, ‖c p‖*(A/R) := sum_le_sum fun p hp => mul_le_mul_of_nonneg_left (htail p hp) (norm_nonneg _)
         _ = (∑ p ∈ ps, ‖c p‖)*(A/R) := (sum_mul ..).symm
         _ ≤ (I*R)*energy*(A/R) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact (sum_pairCoefficients_le s₀ P w).trans (mul_le_mul_of_nonneg_right
                (hcols.trans (mul_le_mul_of_nonneg_left hPR hI)) hen)
         _ = (A*I)*energy := by field_simp
         _ ≤ _ := mul_le_mul_of_nonneg_left hV (by positivity)
  have hrest := (norm_add_le Zm (signedErrors E)).trans (add_le_add hZm (signedErrors_le E hE'))
  change _ ≤ (A*I+Cm+5*Ce)*R^ρ*Z*energy
  calc _ ≤ ‖fixedGcdSum x B π S W M N K g u z - (Zm+signedErrors E)‖ + ‖Zm+signedErrors E‖ := by
             simpa using norm_add_le (fixedGcdSum x B π S W M N K g u z - (Zm+signedErrors E)) (Zm+signedErrors E)
       _ ≤ A*I*V + (Cm*V+5*(Ce*V)) := add_le_add htotal hrest
       _ = _ := by dsimp [V]; ring

end Masullo.QRH.MeanSquare.General
