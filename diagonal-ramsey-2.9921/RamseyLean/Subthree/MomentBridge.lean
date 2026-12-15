import Subthree.PriceBridge
import Subthree.Replacement

/-! Public implication for the proposed Ramsey bound.
The analytic and graph inputs below remain to be supplied. -/
noncomputable section
namespace Subthree
open Regular Numeric Marginal

theorem of_moments (fourier : FourierBounds) {g : Family} {b : Bell}
    (radial : Radial g) (stationary : Box.Necessary) (approximation : Box.Replacement)
    (tests : Tests g b)
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (uses : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Uses (build P hp r) cost) : Conclusion :=
  of_rank_tests fourier (Box.balls radial stationary approximation) tests build represent uses

end Subthree
