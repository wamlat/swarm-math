import Subthree.SmallBridge
import Subthree.TailBridge
import Subthree.BallBridge

/-! Unconditional cost inequalities for the regular part of each listed request. -/
noncomputable section
namespace Subthree
open Regular Numeric Marginal

namespace Regular

theorem scalar_tests : Tests gammaFamily normalBell :=
  Enclose.of_covered Enclose.small_ranks Enclose.tail_ranks

theorem regular_fees : Fees cost :=
  scalar_fees scalar_tests

end Regular

theorem of_fourier (fourier : FourierBounds)
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (uses : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Uses (build P hp r) cost) : Conclusion :=
  of_scalar_tests fourier scalar_tests build represent uses

end Subthree
