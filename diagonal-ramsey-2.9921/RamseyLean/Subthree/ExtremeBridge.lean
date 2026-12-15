import Subthree.ReducedRows
import Subthree.ScalarBridge

/-! Pass from the finite-array sign conditions and the segment
minima to the original Ramsey implication. -/
noncomputable section
namespace Subthree
open Regular Numeric Marginal Marginal.Extreme.Kernel

theorem of_reduced (signs : Signs) (estimates : ReducedBounds)
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (uses : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Uses (build P hp r) cost) : Conclusion :=
  of_fourier (lower_bounds signs estimates) build represent uses

end Subthree
