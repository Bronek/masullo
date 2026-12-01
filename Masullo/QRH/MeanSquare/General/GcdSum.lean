import Masullo.QRH.MeanSquare.General.CutoffIdentity
import Masullo.QRH.MeanSquare.General.Initial

/-! # Reindexing the smoothed square by its exact gcd and column class -/

noncomputable section
open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum
open scoped SchwartzMap

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)

private lemma common_gcd {b c : 𝓘} (g : 𝓘) (h : IsCoprime b c) : gcd (g*b) (g*c) = g := by
  rw [Ideal.gcd_eq_sup, ← Ideal.mul_sup, Ideal.isCoprime_iff_sup_eq.mp h, Ideal.mul_top]

/-- The contribution of every original ordered pair occurs at its exact gcd,
with both reduced columns in the norm shell scaled by N(g). -/
theorem sum_classPairs_by_gcd {U : Type*} (cl : 𝓘 → U) (u : U) (s : 𝓘) {N : ℝ} (hN : 0 ≤ N)
    (z : 𝓘 → ℂ) (F : 𝓘 → 𝓘 → ℂ) :
    let cols := (shell s N).filter (cl · = u)
    (∑ p ∈ cols ×ˢ cols, z p.1 * star (z p.2) * F p.1 p.2) =
      ∑ g ∈ shellDivisors s N, ∑ p ∈ coprimePairs s (N/absNorm g),
        reducedCoeff s N cl g u z p.1 * star (reducedCoeff s N cl g u z p.2) *
          F (g*p.1) (g*p.2) := by
  intro cols
  let key (p : 𝓘 × 𝓘) := gcd p.1 p.2
  have maps (p) (hp : p ∈ cols ×ˢ cols) : key p ∈ shellDivisors s N := by
    have h := (mem_filter.mp (mem_product.mp hp).1).1
    exact mem_biUnion.mpr ⟨_,h,(mem_idealDivisors ((mem_shell hN).mp h).2.2.1.ne_zero).mpr (gcd_dvd_left ..)⟩
  rw [← sum_fiberwise_of_maps_to maps]
  apply sum_congr rfl
  intro g hg
  obtain ⟨q,hq,hgq⟩ := mem_biUnion.mp hg
  have hq₀ := ((mem_shell hN).mp hq).2.2.1.ne_zero
  have hg₀ := ne_zero_of_dvd_ne_zero hq₀ ((mem_idealDivisors hq₀).mp hgq)
  let ps := coprimePairs s (N/absNorm g)
  let good (p : 𝓘 × 𝓘) := g*p.1 ∈ cols ∧ g*p.2 ∈ cols
  have hrestrict : (∑ p ∈ ps, reducedCoeff s N cl g u z p.1 * star (reducedCoeff s N cl g u z p.2) *
      F (g*p.1) (g*p.2)) = ∑ p ∈ ps.filter good, z (g*p.1)*star (z (g*p.2))*F (g*p.1) (g*p.2) := by
    rw [sum_filter]
    apply sum_congr rfl
    intro p _
    simp only [reducedCoeff,cols,mem_filter]
    split_ifs <;> simp_all only [star_zero, zero_mul, mul_zero, and_self, not_true_eq_false]
  rw [hrestrict]
  symm
  refine sum_bij (fun p _ => (g*p.1,g*p.2)) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    obtain ⟨hp,h₁,h₂⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_product.mpr ⟨h₁,h₂⟩, common_gcd g (mem_filter.mp hp).2⟩
  · intro p _ q _ he
    exact Prod.ext (mul_left_cancel₀ hg₀ (congrArg Prod.fst he)) (mul_left_cancel₀ hg₀ (congrArg Prod.snd he))
  · rintro ⟨b,c⟩ hp
    obtain ⟨hp,hg⟩ := mem_filter.mp hp
    obtain ⟨hb,hc⟩ := mem_product.mp hp
    change gcd b c = g at hg
    obtain ⟨d,e,hd,he,hco⟩ := _root_.extract_gcd b c
    rw [hg] at hd he
    have hcop : IsCoprime d e := isCoprime_iff_gcd.mpr (by simpa using hco)
    subst b c
    exact ⟨(d,e),mem_filter.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨reduced_mem hN hg₀ (mem_filter.mp hb).1,reduced_mem hN hg₀ (mem_filter.mp hc).1⟩,hcop⟩,
      hb,hc⟩,rfl⟩

/-- On a starred row the good squarefree part is the row itself. -/
theorem goodSquarefreePart_self {s a : 𝓘} (hs : Squarefree s) (ha : Squarefree a) (hc : IsCoprime a s) :
    goodSquarefreePart hs ⟨a,ha.ne_zero⟩ = a := by
  let t : SquareFactors s := (⟨1,one_dvd _⟩,⟨a,ha,hc⟩,⟨1,one_ne_zero⟩)
  have he : squareFactorsEquiv hs t = ⟨a,ha.ne_zero⟩ := by
    apply Subtype.ext
    change 1*a*1^2 = a
    rw [one_mul,one_pow,mul_one]
  rw [← he,goodSquarefreePart_join]

def squarefreeSize {s : 𝓘} (hs : Squarefree s) (a : 𝓘) : ℝ :=
  if ha : a ≠ 0 then absNorm (goodSquarefreePart hs ⟨a,ha⟩) else 0

variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S
local notation "β" => fun a b => goodIdealCharacter x B π b a

def kummerProfile (b : 𝓘) (v : S) := kummerClass x b v.val

/-- The local sum in [(9)](../../../../docs/gl-sieve/report.md#eq-9 "Report, §4"), including the original coefficients at class u. -/
def fixedGcdSum (W : ℝ → ℂ) (M N K : ℝ) (g : 𝓘)
    (u : (v : S) → Units.ModPow (v.val.adicCompletion k) 2) (z : 𝓘 → ℂ) : ℂ :=
  let w := reducedCoeff s₀ N (kummerProfile x S) g u z
  ∑ p ∈ coprimePairs s₀ (N/absNorm g), w p.1 * star (w p.2) *
    largePart (squarefree_badRadical S) K (fun a => if IsCoprime a (s₀*g) then
      kummerIdealCharacter x B π (p.1*p.2) a * W (absNorm a/M) else 0)

/-- The smoothed square in one class equals the sum of the actual kernels [(9)](../../../../docs/gl-sieve/report.md#eq-9 "Report, §4"). -/
theorem smoothedClass_eq_gcdSum (ht : KummerTameConductor S x B.local)
    {W : 𝓢(ℝ,ℂ)} (hW : IsSieveWeight W) {M N : ℝ} (hM : 0 < M) (hN : 0 ≤ N)
    (K : ℝ) (u : (v : S) → Units.ModPow (v.val.adicCompletion k) 2) (z : 𝓘 → ℂ) :
    let hs := squarefree_badRadical S
    let cols := (shell s₀ N).filter (kummerProfile x S · = u)
    let rows := (smoothedRows s₀ M).filter (K < squarefreeSize hs ·)
    ((∑ a ∈ rows, (W (absNorm a/M)).re * ‖∑ b ∈ cols, z b * β a b‖^2 : ℝ) : ℂ) =
      ∑ g ∈ shellDivisors s₀ N, fixedGcdSum x B π S W M N K g u z := by
  intro hs cols rows
  rw [smoothedGram]
  let cl := kummerProfile x S
  let F (b c : 𝓘) := ∑ a ∈ rows, ((W (absNorm a/M)).re : ℂ) * (β a b * star (β a c))
  rw [← sum_product (f := fun p : 𝓘 × 𝓘 => z p.1 * star (z p.2) * F p.1 p.2)]
  refine Eq.trans ?_ ((sum_classPairs_by_gcd cl u s₀ hN z F).trans ?_)
  · apply sum_congr _ (fun _ _ => rfl)
    ext p
    simp [cols,cl]
  apply sum_congr rfl
  intro g hg
  obtain ⟨q,hq,hgq⟩ := mem_biUnion.mp hg
  have hq₀ := ((mem_shell hN).mp hq).2.2.1.ne_zero
  have hg₀ := ne_zero_of_dvd_ne_zero hq₀ ((mem_idealDivisors hq₀).mp hgq)
  apply sum_congr rfl
  rintro ⟨b,c⟩ hp
  by_cases hb : g*b ∈ shell s₀ N ∧ cl (g*b) = u
  · by_cases hc : g*c ∈ shell s₀ N ∧ cl (g*c) = u
    · congr 1
      have hP := div_nonneg hN (Nat.cast_nonneg (absNorm g))
      obtain ⟨hp,hbc⟩ := mem_filter.mp hp
      obtain ⟨h₁,h₂⟩ := mem_product.mp hp
      obtain ⟨-, -,hbs,hbg⟩ := (mem_shell hP).mp h₁
      obtain ⟨-, -,hcs,hcg⟩ := (mem_shell hP).mp h₂
      have eq (a : 𝓘) (ha : a ≠ 0) := kummerGcdProduct x B π S ht hg₀ hbs hcs hbc
        (hbg.mul_left hcg) ha (fun v hv => congrFun (hb.2.trans hc.2.symm) ⟨v,hv⟩)
      let A (a : 𝓘) := if K < squarefreeSize hs a then β a (g*b) * star (β a (g*c)) else 0
      have he := tsum_smoothedRows s₀ hM hW A
      unfold F
      change (∑ a ∈ (smoothedRows s₀ M).filter _, _) = _
      rw [sum_filter]
      calc _ = ∑ a ∈ smoothedRows s₀ M, A a * W (absNorm a/M) := by
                 apply sum_congr rfl
                 intro a _
                 have hreal : ((W (absNorm a/M)).re : ℂ) = W (absNorm a/M) :=
                   Complex.ext rfl (by simp [hW.1])
                 dsimp only [A]
                 rw [hreal]
                 split_ifs <;> ring
           _ = _ := by
             rw [← he]
             apply tsum_congr
             intro a
             have ha := a.prop
             simp only [A, squarefreeSize, eq a.val a.prop, IsCoprime.mul_right_iff]
             split_ifs <;> simp_all only [and_self, not_true_eq_false, zero_mul]
    · simp only [reducedCoeff, cl] at hc ⊢
      simp [hc]
  · simp only [reducedCoeff, cl] at hb ⊢
    simp [hb]

end Masullo.QRH.MeanSquare.General
