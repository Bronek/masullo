import Masullo.QRH.MeanSquare.SieveDualExpansion
import Masullo.QRH.MeanSquare.SieveDirectExpansion
import Masullo.QRH.MeanSquare.SieveErrorBound
import Masullo.QRH.MeanSquare.SieveTheoremFourThree

/-!
# Theorem 4.3 of Goldmakher–Louvel

Expanding [§4, (9)](../../../docs/gl-sieve/report.md#eq-9), summing the errors of [§4, (12)](../../../docs/gl-sieve/report.md#eq-12) and using the
[main-term bound after (14)](../../../docs/gl-sieve/report.md#eq-14) gives the local estimate of [§5, (15)](../../../docs/gl-sieve/report.md#eq-15) for every sieve weight.
Summing the gcds gives Theorem 4.3 in [§5, (16)](../../../docs/gl-sieve/report.md#eq-16) and hence `EisensteinGoldmakherLouvel`. The only input is
`DeloupTuraevTheorem1`.
-/

open scoped SchwartzMap

namespace Masullo.QRH.MeanSquare

/-- The fixed-gcd estimate in [§5, (15)](../../../docs/gl-sieve/report.md#eq-15) for every sieve weight. -/
theorem localGcdEstimate (quad : DeloupTuraevTheorem1) {α : ℝ} (hα : 1 ≤ α)
    (hE : ShellExponent α) {W : 𝓢(ℝ, ℂ)} (hW : IsSieveWeight W) : LocalGcdEstimate α W :=
  localGcdEstimate_of_main quad hα hE hW
    (explicitFormula_of_expansions (dualExpansion quad hW) (directExpansion quad hW))
    (errorBound quad hα hE W)

/-- Theorem 4.3 of Goldmakher–Louvel. -/
theorem theoremFourThreeStep (quad : DeloupTuraevTheorem1) : TheoremFourThreeStep :=
  theoremFourThreeStep_of_local fun _ hα1 _ hE =>
    let ⟨W, hW⟩ := exists_sieveWeight
    ⟨W, hW, localGcdEstimate quad hα1.le hE hW⟩

/-- The Eisenstein large sieve of Goldmakher–Louvel from `DeloupTuraevTheorem1`. -/
theorem eisensteinGoldmakherLouvel_of_deloupTuraev (quad : DeloupTuraevTheorem1) :
    EisensteinGoldmakherLouvel :=
  eisensteinGoldmakherLouvel_of_theoremFourThreeStep (theoremFourThreeStep quad)

end Masullo.QRH.MeanSquare
