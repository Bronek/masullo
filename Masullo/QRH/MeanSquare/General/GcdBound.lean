import Masullo.QRH.MeanSquare.General.GcdSum

/-! # Summing fixed-gcd estimates before taking the supremum over coefficients -/

noncomputable section
open Classical NumberField Ideal Finset IsDedekindDomain HeightOneSpectrum
open scoped SchwartzMap

namespace Masullo.QRH.MeanSquare.General

variable {k : Type} [Field k] [NumberField k]
local notation "𝓘" => Ideal (𝓞 k)
variable (x : Ideal (𝓞 k) → kˣ) (B : SquarePairings k)
variable (π : ∀ v : HeightOneSpectrum (𝓞 k), (v.adicCompletion k)ˣ)
variable (S : Finset (HeightOneSpectrum (𝓞 k)))
local notation "s₀" => badRadical S
local notation "β" => fun a b => goodIdealCharacter x B π b a
abbrev KummerProfiles (S : Finset (HeightOneSpectrum (𝓞 k))) :=
  (v : S) → Units.ModPow (v.val.adicCompletion k) 2

local notation "V" => KummerProfiles S

/-- The cost of summing [(9)](../../../../docs/gl-sieve/report.md#eq-9 "Report, §4") is the cardinality of the profile group and one
divisor count per column. L is any common bound for the normalised local sums. -/
theorem sieveBound_of_fixedGcd (ht : KummerTameConductor S x B.local)
    {W : 𝓢(ℝ,ℂ)} (hW : IsSieveWeight W) {M N K L T : ℝ} (hM : 0 < M) (hN : 0 ≤ N)
    (hKM : K ≤ M) (hL : 0 ≤ L) (hT : ∀ b ∈ shell s₀ N, ((idealDivisors b).card : ℝ) ≤ T)
    (bound : ∀ g ∈ shellDivisors s₀ N, ∀ (u : V) (z : 𝓘 → ℂ),
      ‖fixedGcdSum x B π S W M N K g u z‖ ≤ L * ∑ b ∈ shell s₀ (N/absNorm g),
        ‖reducedCoeff s₀ N (kummerProfile x S) g u z b‖^2) :
    SieveBound (shell s₀ M) (shell s₀ N) β (Nat.card V * L * T) := by
  classical
  let : Finite V := finiteAdicProfiles S
  let : Fintype V := Fintype.ofFinite V
  let hs := squarefree_badRadical S
  let cl := kummerProfile x S
  let rows := (smoothedRows s₀ M).filter (K < squarefreeSize hs ·)
  have sub : shell s₀ M ⊆ rows := by
    intro a ha
    obtain ⟨h₁,-,h₂,h₃⟩ := (mem_shell hM.le).mp ha
    refine mem_filter.mpr ⟨shell_subset_smoothedRows _ hM.le ha,?_⟩
    rw [squarefreeSize,dite_eq_left (show a ≠ 0 from h₂.ne_zero),goodSquarefreePart_self hs h₂ h₃]
    exact hKM.trans_lt h₁
  intro z
  let cols (u : V) := (shell s₀ N).filter (cl · = u)
  let y (u : V) (a : 𝓘) := ‖∑ b ∈ cols u, z b*β a b‖^2
  have maj (u : V) :
      ∑ a ∈ shell s₀ M, y u a ≤ ∑ g ∈ shellDivisors s₀ N, ‖fixedGcdSum x B π S W M N K g u z‖ := by
    calc _ ≤ ∑ a ∈ shell s₀ M, (W (absNorm a/M)).re*y u a := by
               apply sum_le_sum
               intro a ha
               obtain ⟨h₁,h₂,-⟩ := (mem_shell hM.le).mp ha
               exact le_mul_of_one_le_left (sq_nonneg _) (hW.2.2.1 _ ((le_div_iff₀ hM).mpr
                 (by linarith)) ((div_le_iff₀ hM).mpr h₂))
         _ ≤ ∑ a ∈ rows, (W (absNorm a/M)).re*y u a :=
               sum_le_sum_of_subset_of_nonneg sub (fun a _ _ => mul_nonneg (hW.2.1 _) (sq_nonneg _))
         _ ≤ _ := by
               apply (le_abs_self _).trans
               rw [← Real.norm_eq_abs, ← Complex.norm_real]
               convert (norm_sum_le _ _ : ‖∑ g ∈ shellDivisors s₀ N, fixedGcdSum x B π S W M N K g u z‖ ≤ _) using 1
               rw [smoothedClass_eq_gcdSum x B π S ht hW hM hN K u z]
  let q := (Nat.card V : ℝ)
  have hq : 0 ≤ q := Nat.cast_nonneg _
  have split (a : 𝓘) : ‖∑ b ∈ shell s₀ N, z b*β a b‖^2 ≤ q*∑ u : V, y u a := by
    rw [← sum_fiberwise (shell s₀ N) cl]
    calc _ ≤ (∑ u : V, ‖∑ b ∈ cols u, z b*β a b‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
         _ ≤ _ := by simpa only [q,Nat.card_eq_fintype_card,card_univ,y] using
                        (sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun u => ‖∑ b ∈ cols u, z b*β a b‖))
  calc _ ≤ ∑ a ∈ shell s₀ M, q*∑ u : V, y u a := sum_le_sum fun a _ => split a
       _ = q*∑ u : V, ∑ a ∈ shell s₀ M, y u a := by rw [← mul_sum,sum_comm]
       _ ≤ q*∑ u : V, ∑ g ∈ shellDivisors s₀ N, ‖fixedGcdSum x B π S W M N K g u z‖ :=
         mul_le_mul_of_nonneg_left (sum_le_sum fun u _ => maj u) hq
       _ ≤ q*∑ g ∈ shellDivisors s₀ N, ∑ u : V, L*∑ b ∈ shell s₀ (N/absNorm g), ‖reducedCoeff s₀ N cl g u z b‖^2 := by
         rw [sum_comm]
         gcongr with g hg u
         exact bound g hg u z
       _ = q*(L*∑ b ∈ shell s₀ N, (idealDivisors b).card*‖z b‖^2) := by
         simp_rw [← mul_sum]
         rw [sum_reduced_energy s₀ hN cl z]
       _ ≤ q*(L*(T*∑ b ∈ shell s₀ N, ‖z b‖^2)) := by
         rw [mul_sum (shell s₀ N) _ T]
         gcongr with b hb
         exact hT b hb
       _ = _ := by dsimp [q]; ring

end Masullo.QRH.MeanSquare.General
