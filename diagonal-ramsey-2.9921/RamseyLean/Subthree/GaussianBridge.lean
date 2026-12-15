import Subthree.MomentBridge
import Subthree.ReplaceLinear

/-! The price tests now refer to explicit gamma and normal quantiles.
Only the maximality condition remains from the ball extremum argument. -/
noncomputable section
namespace Subthree
open Regular Numeric Marginal

theorem of_gaussian_tests (fourier : FourierBounds) (stationary : Box.Necessary)
    (tests : Tests gammaFamily normalBell)
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (uses : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Uses (build P hp r) cost) : Conclusion :=
  of_rank_tests fourier (Append.balls stationary) tests build represent uses

end Subthree
