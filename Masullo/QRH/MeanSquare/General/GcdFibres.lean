import Masullo.QRH.MeanSquare.General.DivisorSeparation
import Masullo.QRH.MeanSquare.General.KummerFamily

/-! # Gcd and reciprocity-class fibres of a column shell -/

noncomputable section

open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum UniqueFactorizationMonoid

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
local notation "𝓟" => HeightOneSpectrum (𝓞 k)

/-- Divisors of the original columns, including the column itself. -/
def shellDivisors (s : 𝓘) (N : ℝ) : Finset 𝓘 := (shell s N).biUnion idealDivisors

def reducedCoeff {U : Type*} (s : 𝓘) (N : ℝ) (cl : 𝓘 → U) (g : 𝓘) (u : U)
    (z : 𝓘 → ℂ) (b : 𝓘) : ℂ :=
  if g*b ∈ shell s N ∧ cl (g*b) = u then z (g*b) else 0

private lemma reduced_mem {s g b : 𝓘} {N : ℝ} (hN : 0 ≤ N) (hg : g ≠ 0)
    (hb : g*b ∈ shell s N) : b ∈ shell s (N/absNorm g) := by
  have hG : 0 < (absNorm g : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hg)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := (mem_shell hN).mp hb
  rw [map_mul, Nat.cast_mul] at h₁ h₂
  rw [mem_shell (div_nonneg hN hG.le), div_lt_iff₀ hG, ← mul_div_assoc, le_div_iff₀ hG]
  rw [mul_comm (absNorm g : ℝ)] at h₁ h₂
  exact ⟨h₁,h₂,h₃.squarefree_of_dvd (dvd_mul_left _ _),h₄.of_isCoprime_of_dvd_left (dvd_mul_left _ _)⟩

/-- Exact energy multiplicity in §5. Each original column occurs once for
each ideal divisor, in precisely its own class. -/
theorem sum_reduced_energy {U : Type*} [Fintype U] (s : 𝓘) {N : ℝ} (hN : 0 ≤ N)
    (cl : 𝓘 → U) (z : 𝓘 → ℂ) :
    ∑ g ∈ shellDivisors s N, ∑ u : U, ∑ b ∈ shell s (N/absNorm g), ‖reducedCoeff s N cl g u z b‖^2 =
      ∑ b ∈ shell s N, (idealDivisors b).card * ‖z b‖^2 := by
  have flip (g : 𝓘) (hg : g ∈ shellDivisors s N) (u : U) :
      ∑ b ∈ shell s (N/absNorm g), ‖reducedCoeff s N cl g u z b‖^2 =
        ∑ b ∈ ((shell s N).filter (g ∣ ·)).filter (fun b => cl b = u), ‖z b‖^2 := by
    obtain ⟨q,hq,hgq⟩ := mem_biUnion.mp hg
    have hq₀ := ((mem_shell hN).mp hq).2.2.1.ne_zero
    have hg₀ := ne_zero_of_dvd_ne_zero hq₀ ((mem_idealDivisors hq₀).mp hgq)
    simp only [reducedCoeff, apply_ite (fun c : ℂ => ‖c‖), norm_zero, ite_pow, zero_pow (by decide : 2 ≠ 0)]
    rw [← sum_filter, ← sum_image (f := fun a => ‖z a‖^2) (g := (g*·)) (fun a _ b _ he => mul_left_cancel₀ hg₀ he)]
    congr 1
    ext b
    simp only [mem_image, mem_filter]
    constructor
    · rintro ⟨a,⟨_,hb,hc⟩,rfl⟩
      exact ⟨⟨hb,dvd_mul_right _ _⟩,hc⟩
    · rintro ⟨⟨hb,⟨a,rfl⟩⟩,hc⟩
      exact ⟨a,⟨reduced_mem hN hg₀ hb,hb,hc⟩,rfl⟩
  calc _ = ∑ g ∈ shellDivisors s N, ∑ b ∈ (shell s N).filter (g ∣ ·), ‖z b‖^2 := by
             apply sum_congr rfl
             intro g hg
             simp_rw [flip g hg]
             exact sum_fiberwise _ _ _
       _ = _ := by
         simp_rw [sum_filter]
         rw [sum_comm]
         apply sum_congr rfl
         intro b hb
         have he : (shellDivisors s N).filter (· ∣ b) = idealDivisors b := by
           ext d
           rw [mem_filter, mem_idealDivisors ((mem_shell hN).mp hb).2.2.1.ne_zero]
           exact and_iff_right_of_imp fun hd => mem_biUnion.mpr ⟨b,hb,
             (mem_idealDivisors ((mem_shell hN).mp hb).2.2.1.ne_zero).mpr hd⟩
         rw [← sum_filter, he, sum_const, nsmul_eq_mul]

/-- The square of the good character detects common prime divisors on all
nonzero rows. Ramified factors at good primes retain their zero extension. -/
theorem goodIdealCharacter_square (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
    (π : ∀ v : 𝓟, (v.adicCompletion k)ˣ) (b : 𝓘) (a : 𝓘) (ha : a ≠ 0) :
    goodIdealCharacter x B π b a ^ 2 = if IsCoprime a b then 1 else 0 := by
  induction a using induction_on_prime with
  | h₁ => contradiction
  | h₂ a h =>
    have he : a = 1 := by simpa using h
    rw [he, map_one, ite_eq_left isCoprime_one_left, one_pow]
  | h₃ a p ha₀ hp ih =>
    rw [map_mul, mul_pow, ih ha₀, IsCoprime.mul_left_iff]
    have hcop : IsCoprime p b ↔ ¬p ∣ b := by
      rw [Ideal.isCoprime_iff_gcd, ← hp.irreducible.gcd_eq_one_iff]
    by_cases hd : p ∣ b
    · simp [hcop,hd,(goodIdealCharacter_prime x B π hp).1 hd]
    · simp [hcop,hd,(goodIdealCharacter_prime x B π hp).2 hd]

/-- Removing a common gcd on a good row gives exactly the primitive product
of the coprime, equal-profile reduced columns, with a zero when the row meets g. -/
theorem kummerGcdProduct (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
    (π : ∀ v : 𝓟, (v.adicCompletion k)ˣ) (S : Finset 𝓟) (ht : KummerTameConductor S x B.local)
    {g b c a : 𝓘} (hg : g ≠ 0) (hb : Squarefree b) (hc : Squarefree c) (hbc : IsCoprime b c)
    (hgood : IsCoprime (b*c) (badRadical S)) (ha : a ≠ 0)
    (hcl : ∀ v ∈ S, kummerClass x (g*b) v = kummerClass x (g*c) v) :
    goodIdealCharacter x B π (g*b) a * star (goodIdealCharacter x B π (g*c) a) =
      if IsCoprime a g then kummerIdealCharacter x B π (b*c) a else 0 := by
  have eqCl (v) (hv : v ∈ S) := mul_left_cancel
    ((kummerClass_mul x hg hb.ne_zero v).symm.trans ((hcl v hv).trans (kummerClass_mul x hg hc.ne_zero v)))
  have re (j : 𝓘) : star (goodIdealCharacter x B π j a) = goodIdealCharacter x B π j a := by
    have h := goodIdealCharacter_square x B π j a ha
    by_cases hj : IsCoprime a j
    · rw [ite_eq_left hj, sq_eq_one_iff] at h
      rcases h with h | h <;> simp [h]
    · rw [ite_eq_right hj, pow_eq_zero_iff (by decide : 2 ≠ 0)] at h
      simp [h]
  rw [re, goodIdealCharacter_index_mul x B π hg hb.ne_zero,
    goodIdealCharacter_index_mul x B π hg hc.ne_zero, mul_mul_mul_comm, ← sq,
    goodIdealCharacter_square x B π g a ha, ← kummerProductValue x B π S ht hb hc hbc hgood eqCl]
  split_ifs <;> simp

end Masullo.QRH.MeanSquare.General
