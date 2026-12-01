import Masullo.QRH.MeanSquare.General.KummerFamily

/-! # The first dual summation at fixed gcd -/

noncomputable section

open Classical Ideal NumberField IsDedekindDomain HeightOneSpectrum Finset

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
local notation "𝓘₊" => {a : 𝓘 // a ≠ 0}

private def principal : 𝓘 →*₀ ℂ where
  toFun a := if a = 0 then 0 else 1
  map_zero' := ite_eq_left rfl
  map_one' := ite_eq_right one_ne_zero
  map_mul' a b := by by_cases h : a = 0 <;> by_cases h' : b = 0 <;> simp only [mul_eq_zero, h, h', or_false, ↓reduceIte, zero_mul, mul_zero, one_mul]

omit [NumberField k] in
private lemma principal_ray : IsRayCharacter (1 : 𝓘) principal := by
  refine ⟨one_ne_zero, fun a => ?_, fun x hx _ => ?_⟩
  · change (if a = 0 then (0:ℂ) else 1) ≠ 0 ↔ _
    by_cases h : a = 0 <;> simp only [h, ↓reduceIte, isCoprime_one_right, and_true, ne_eq, not_true_eq_false, one_ne_zero, not_false_eq_true]
  · exact ite_eq_right (show Ideal.span {x} ≠ 0 by simpa only [Ne, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] using hx)

omit [NumberField k] in
/-- A character of nonunit primitive conductor qualifies for the
nonprincipal functional equation, including characters with zero ideal values. -/
theorem primitive_nonprincipal {f : 𝓘} {χ : 𝓘 →*₀ ℂ} (hf : IsPrimitiveRayCharacter f χ)
    (hn : f ≠ 1) : ∃ a, χ a ≠ 0 ∧ χ a ≠ 1 := by
  by_contra! h
  apply hn
  refine (hf.2 1 (one_dvd _) principal principal_ray (fun a ha hc => ?_)).symm
  change (if a = 0 then 0 else 1) = χ a
  rw [ite_eq_right ha, h a ((hf.1.2.1 a).mpr ⟨ha,hc⟩)]

variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))

/-- The unrestricted kernel before subtracting the small squarefree part in [(9)](../../../../docs/gl-sieve/report.md#eq-9 "Report, §4").
The dual scale and leading factor retain the norm of the specific divisor of
`sg`. The absolute bound is uniform even when that divisor meets the conductor. -/
theorem kummerPairSummation {W H : ℝ → ℂ} (fe : QuadraticHeckeSummation k W H)
    (ht : KummerTameConductor S x B.local) (ray : KummerRayRealisation x B π S) :
    ∃ C ≥ (0 : ℝ), ∀ {b c : 𝓘}, Squarefree b → Squarefree c → IsCoprime b c →
      IsCoprime (b*c) (badRadical S) → b*c ≠ 1 → (∀ v ∈ S, kummerClass x b v = kummerClass x c v) →
      ∀ (m : 𝓘), Squarefree m → ∀ M : ℝ, 0 < M →
      let F : ℝ := absNorm (b*c)
      let Ψ := kummerIdealCharacter x B π (b*c)
      let T := ∑' a : 𝓘₊, if IsCoprime a.val m then Ψ a.val * W (absNorm a.val/M) else 0
      T = (∑ e ∈ idealDivisors m, mu e * Ψ e * (M/(absNorm e*√F) : ℝ) *
        ∑' a : 𝓘₊, Ψ a.val * H (M*absNorm a.val/((absNorm e : ℝ)*F))) ∧
        ‖T‖ ≤ (idealDivisors m).card*(C*√F) := by
  obtain ⟨C,hC,h⟩ := coprimeTwistedBound fe
  refine ⟨C,hC,?_⟩
  intro b c hb hc hbc hg hn hcl m hm M hM F Ψ T
  have hrepr := ray (b*c) (squarefree_mul_iff.mpr ⟨hbc.isRelPrime,hb,hc⟩) hg
  rw [kummerConductor_of_same_profile S x B.local ht hb hc hbc (avoids_badRadical hg) hcl] at hrepr
  have hnp := primitive_nonprincipal hrepr hn
  have hq := kummerQuadratic x B π (b*c)
  refine ⟨?_, h _ Ψ hrepr hq hnp m hm M hM⟩
  obtain ⟨_,_,summ⟩ := fe
  change (∑' a : 𝓘₊, if IsCoprime a.val m then Ψ a.val * W (absNorm a.val/M) else 0) = _
  rw [coprimeTsum_eq hm (fun a => Ψ a * W (absNorm a/M)) (summ _ Ψ hrepr hq hnp M hM).1]
  apply sum_congr rfl
  intro e he
  have he₀ := ne_zero_of_dvd_ne_zero hm.ne_zero ((mem_idealDivisors hm.ne_zero).mp he)
  have hE : 0 < (absNorm e : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr he₀)
  have hr (a : 𝓘) : (absNorm (e*a) : ℝ)/M = absNorm a/(M/absNorm e) := by
    rw [map_mul, Nat.cast_mul, div_div_eq_mul_div, mul_comm]
  simp_rw [hr, map_mul, mul_assoc, tsum_mul_left]
  rw [(summ _ Ψ hrepr hq hnp _ (div_pos hM hE)).2.2.1]
  have hscale (a : 𝓘₊) : M/absNorm e*absNorm a.val/F = M*absNorm a.val/((absNorm e : ℝ)*F) := by ring
  change mu e * (Ψ e * (↑(M/absNorm e/√F) * ∑' a : 𝓘₊, Ψ a.val * H (M/absNorm e*absNorm a.val/F))) = _
  simp_rw [hscale, div_div]

/-- The unrestricted reduced-pair sum, the case `K < 1` in §5. On a starred
`P`-shell with `P ≥ 1` every pair has nonunit conductor. This gives the cost
`τ(m) P²` times the energy before using the window `P² ≤ M`. -/
theorem kummerUnrestrictedPairBound {W H : ℝ → ℂ} (fe : QuadraticHeckeSummation k W H)
    (ht : KummerTameConductor S x B.local) (ray : KummerRayRealisation x B π S) :
    ∃ A ≥ (0 : ℝ), ∀ {P M : ℝ}, 1 ≤ P → 0 < M → ∀ {m : 𝓘}, Squarefree m →
      ∀ w : 𝓘 → ℂ, (∀ p ∈ coprimePairs (badRadical S) P, w p.1 ≠ 0 → w p.2 ≠ 0 →
        ∀ v ∈ S, kummerClass x p.1 v = kummerClass x p.2 v) →
      ‖∑ p ∈ coprimePairs (badRadical S) P, w p.1 * star (w p.2) *
        ∑' a : 𝓘₊, if IsCoprime a.val m then kummerIdealCharacter x B π (p.1*p.2) a.val *
          W (absNorm a.val/M) else 0‖ ≤
        A*(idealDivisors m).card*P^2*∑ b ∈ shell (badRadical S) P, ‖w b‖^2 := by
  obtain ⟨C,hC,hpair⟩ := kummerPairSummation x B π S fe ht ray
  obtain ⟨C₀,h₀⟩ := exists_card_idealsLe_le k
  let C₁ := max 0 C₀
  have hC₁ : 0 ≤ C₁ := le_max_left _ _
  refine ⟨4*C*C₁,by positivity,?_⟩
  intro P M hP hM m hm w hcl
  let s := badRadical S
  let cols := shell s P
  let ps := coprimePairs s P
  let T (p : 𝓘 × 𝓘) := ∑' a : 𝓘₊, if IsCoprime a.val m then
    kummerIdealCharacter x B π (p.1*p.2) a.val * W (absNorm a.val/M) else 0
  let t := ((idealDivisors m).card : ℝ)*(C*(2*P))
  have ht₀ : 0 ≤ t := by dsimp [t]; positivity
  have hP₀ := zero_le_one.trans hP
  have hcols : (cols.card : ℝ) ≤ C₁*(2*P) := by
    have hsub : cols ⊆ idealsLe k (2*P) := fun b hb =>
      (mem_idealsLe (by positivity)).mpr (((mem_shell hP₀).mp hb).2.1)
    exact (Nat.cast_le.mpr (card_le_card hsub)).trans ((h₀ _ (by linarith)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))
  have one (p : 𝓘 × 𝓘) (hp : p ∈ ps) (hb₀ : w p.1 ≠ 0) (hc₀ : w p.2 ≠ 0) : ‖T p‖ ≤ t := by
    obtain ⟨hbc,co⟩ := mem_filter.mp hp
    obtain ⟨hb,hc⟩ := mem_product.mp hbc
    obtain ⟨hb₁,hb₂,hb₃,hb₄⟩ := (mem_shell hP₀).mp hb
    obtain ⟨hc₁,hc₂,hc₃,hc₄⟩ := (mem_shell hP₀).mp hc
    have hF : (absNorm (p.1*p.2) : ℝ) = absNorm p.1*(absNorm p.2 : ℝ) := by rw [map_mul, Nat.cast_mul]
    have hn : p.1*p.2 ≠ 1 := by
      intro he
      rw [he, map_one, Nat.cast_one] at hF
      nlinarith [mul_lt_mul_of_pos_left (hP.trans_lt hc₁) (zero_lt_one.trans (hP.trans_lt hb₁))]
    have hsq : √(absNorm (p.1*p.2) : ℝ) ≤ 2*P := by
      rw [Real.sqrt_le_left (by positivity), hF, sq]
      exact mul_le_mul hb₂ hc₂ (by positivity) (by positivity)
    exact (hpair hb₃ hc₃ co (hb₄.mul_left hc₄) hn (hcl p hp hb₀ hc₀) m hm M hM).2.trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsq hC) (by positivity))
  change ‖∑ p ∈ ps, w p.1 * star (w p.2) * T p‖ ≤ _
  calc _ ≤ ∑ p ∈ ps, ‖w p.1 * star (w p.2) * T p‖ := norm_sum_le _ _
       _ ≤ ∑ p ∈ ps, (‖w p.1‖*‖w p.2‖)*t := by
         apply sum_le_sum
         intro p hp
         by_cases hb : w p.1 = 0
         · simp [hb]
         by_cases hc : w p.2 = 0
         · simp [hc]
         simp only [norm_mul, norm_star]
         exact mul_le_mul_of_nonneg_left (one p hp hb hc) (by positivity)
       _ ≤ ∑ p ∈ cols ×ˢ cols, (‖w p.1‖*‖w p.2‖)*t :=
         sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
       _ = (∑ b ∈ cols, ‖w b‖)^2*t := by rw [← sum_mul, sq, sum_mul_sum, sum_product]
       _ ≤ (C₁*(2*P))*(∑ b ∈ cols, ‖w b‖^2)*t := by
         exact mul_le_mul_of_nonneg_right (sq_sum_le_card_mul_sum_sq.trans
           (mul_le_mul_of_nonneg_right hcols (sum_nonneg fun _ _ => sq_nonneg _))) ht₀
       _ = _ := by dsimp only [t, cols, s]; ring

end Masullo.QRH.MeanSquare.General
