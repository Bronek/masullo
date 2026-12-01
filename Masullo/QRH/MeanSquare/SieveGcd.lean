import Masullo.QRH.MeanSquare.SieveInitial
import Masullo.QRH.MeanSquare.FamilyReciprocity

/-!
# The local fixed-gcd sum

In [§4, (9)](../../../docs/gl-sieve/report.md#eq-9) write a good row as `a = a₁ a₂ v²` with `a₂`
squarefree and prime to six, and `s(a) = N a₂` (`sqfreeNorm`). For a pair of columns `b, c` of
one class with `b + c = g`, the local sum `Σ₃(M, N, K, g, u, z)` (`localSum`) runs over the
rows of norm at most `3M` with `s(a) > K`, weighted by `W(N a / M)`. The fixed-gcd estimate in [§5, (15)](../../../docs/gl-sieve/report.md#eq-15)
(`LocalGcdEstimate`) bounds it uniformly in `M, N, K, g, u, z` inside [GL’s cut-off window at (10)](../../../docs/gl-sieve/report.md#eq-10).
-/

noncomputable section

open NumberField Ideal UniqueFactorizationMonoid
open scoped ComplexConjugate SchwartzMap

namespace Masullo.QRH.MeanSquare

local notation "𝓔" => 𝓞 (CyclotomicField 3 ℚ)

instance : Fintype QuadraticFamilyClass := Fintype.ofFinite _

open Classical in
/-- The part of the squarefree kernel prime to six: `a₂` in `a = a₁ a₂ v²`. -/
def goodOddPart (a : Ideal 𝓔) : Ideal 𝓔 :=
  ∏ p ∈ (normalizedFactors a).toFinset.filter
    (fun p => Odd ((normalizedFactors a).count p) ∧ IsCoprime p (span {(6 : 𝓔)})), p

/-- `s(a) = N a₂`. -/
def sqfreeNorm (a : Ideal 𝓔) : ℝ := absNorm (goodOddPart a)

lemma goodOddPart_of_starred {a : Ideal 𝓔} (ha : Starred a) : goodOddPart a = a := by
  classical
  have hnd := (squarefree_iff_nodup_normalizedFactors ha.1.1).mp ha.2
  have hf : (normalizedFactors a).toFinset.filter
      (fun p => Odd ((normalizedFactors a).count p) ∧ IsCoprime p (span {(6 : 𝓔)})) =
      (normalizedFactors a).toFinset := by
    refine Finset.filter_true_of_mem fun p hp => ?_
    rw [Multiset.mem_toFinset] at hp
    refine ⟨by rw [Multiset.count_eq_one_of_mem hnd hp]; exact odd_one, ?_⟩
    exact ha.1.2.of_isCoprime_of_dvd_left (dvd_of_mem_normalizedFactors hp)
  unfold goodOddPart
  convert prod_normalizedFactors_eq_self ha.1.1
  rw [hf, Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnd,
    Multiset.map_id']

lemma sqfreeNorm_of_starred {a : Ideal 𝓔} (ha : Starred a) : sqfreeNorm a = absNorm a := by
  rw [sqfreeNorm, goodOddPart_of_starred ha]

open Classical in
/-- Good rows with large squarefree part, `N a ≤ 3M` (the weight vanishes beyond `5M/2`). -/
def gcdRows (M K : ℝ) : Finset (Ideal 𝓔) :=
  (idealsLe (3 * M)).filter fun a => AwayFromSix a ∧ K < sqfreeNorm a

open Classical in
/-- Ordered column pairs of the shell with gcd `g`, both of class `u`. -/
def gcdPairs (N : ℝ) (g : Ideal 𝓔) (u : QuadraticFamilyClass) : Finset (Ideal 𝓔 × Ideal 𝓔) :=
  (sieveShell N ×ˢ sieveShell N).filter fun p =>
    p.1 ⊔ p.2 = g ∧ familyClass p.1 = u ∧ familyClass p.2 = u

/-- `Σ₃(M, N, K, g, u, z)`, in the original column indices. -/
def localSum (W : 𝓢(ℝ, ℂ)) (M N K : ℝ) (g : Ideal 𝓔) (u : QuadraticFamilyClass)
    (z : Ideal 𝓔 → ℂ) : ℂ :=
  ∑ p ∈ gcdPairs N g u, z p.1 * conj (z p.2) *
    ∑ a ∈ gcdRows M K, W (absNorm a / M) * (familyEntry a p.1 * familyEntry a p.2)

open Classical in
/-- The squared norm of the [reduced coefficients before (9)](../../../docs/gl-sieve/report.md#eq-9). -/
def localNormSq (N : ℝ) (g : Ideal 𝓔) (u : QuadraticFamilyClass) (z : Ideal 𝓔 → ℂ) : ℝ :=
  ∑ b ∈ (sieveShell N).filter (fun b => g ∣ b ∧ familyClass b = u), ‖z b‖ ^ 2

/-- The fixed-gcd form of Proposition 5.2 in [§5, (15)](../../../docs/gl-sieve/report.md#eq-15), uniform in `M, N, K, g, u, z` inside [GL’s cut-off window at (10)](../../../docs/gl-sieve/report.md#eq-10). -/
def LocalGcdEstimate (α : ℝ) (W : 𝓢(ℝ, ℂ)) : Prop :=
  ∀ ν ρ : ℝ, 0 < ν → 0 < ρ → ∃ C : ℝ, 0 ≤ C ∧
    ∀ M N K : ℝ, 1 ≤ M → 1 ≤ N → 0 < K →
      N ^ 2 / M * (M * N) ^ ν ≤ K → K ≤ M * (M * N) ^ (-ν) →
      ∀ (g : Ideal 𝓔) (u : QuadraticFamilyClass) (z : Ideal 𝓔 → ℂ),
        ‖localSum W M N K g u z‖ ≤ C * (2 * M * N) ^ ρ * localNormSq N g u z *
          (M + N / absNorm g + √M * K ^ (α - 1 / 2) + N / absNorm g * √(M / K))

end Masullo.QRH.MeanSquare
