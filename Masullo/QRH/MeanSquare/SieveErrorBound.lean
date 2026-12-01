import Masullo.QRH.MeanSquare.SieveErrorTwo
import Masullo.QRH.MeanSquare.SieveErrorThree
import Masullo.QRH.MeanSquare.SieveErrorDirect

/-!
# The sum of the five errors

The [estimate following (13)](../../../docs/gl-sieve/report.md#eq-13) sums the five errors over the row blocks.
-/

open NumberField
open scoped SchwartzMap

namespace Masullo.QRH.MeanSquare

/-- The [sum of the errors after (13)](../../../docs/gl-sieve/report.md#eq-13) over all row blocks, for `1 ≤ α` under `(E_α)`. -/
theorem errorBound (quad : DeloupTuraevTheorem1) {α : ℝ} (hα : 1 ≤ α) (hE : ShellExponent α)
    (W : 𝓢(ℝ, ℂ)) : ErrorBound α W :=
  errorBound_of_blocks (by linarith) fun j => by
    fin_cases j
    · exact blockErrorBound_one quad hα hE W
    · exact blockErrorBound_two quad hα hE W
    · exact blockErrorBound_three quad hα hE W
    · exact blockErrorBound_four quad hα hE W
    · exact blockErrorBound_five quad hα hE W

end Masullo.QRH.MeanSquare
