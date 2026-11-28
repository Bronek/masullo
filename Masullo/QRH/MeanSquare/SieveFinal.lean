import Masullo.QRH.MeanSquare.SieveDualExpansion
import Masullo.QRH.MeanSquare.SieveDirectExpansion
import Masullo.QRH.MeanSquare.SieveErrorBound
import Masullo.QRH.MeanSquare.SieveTheoremFourThree

/-!
# Theorem 4.3 of Goldmakher–Louvel

`gl-note/repair/lemma72-corrected.md`: the explicit formula (§3), the error estimate (12) and
the main-term bound (15) give the local estimate (16) for every sieve weight, and (16) gives
Theorem 4.3 and hence `EisensteinGoldmakherLouvel`. The only input is
`DeloupTuraevTheorem1`.
-/

open scoped SchwartzMap

namespace Masullo.QRH.MeanSquare

/-- (16) for every sieve weight. -/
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
