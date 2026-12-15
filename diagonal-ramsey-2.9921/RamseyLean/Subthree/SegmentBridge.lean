import Subthree.GammaOrder

/-! The independent-law problem is reduced to explicit estimates on
the variance segments. All sign and zero-count conditions are discharged. -/
noncomputable section
namespace Subthree
open Regular Numeric Marginal Marginal.Extreme

theorem independent_of_segments (estimates : Kernel.ReducedBounds) : FourierBounds :=
  Kernel.lower_bounds Inverse.signs estimates

theorem of_segments (estimates : Kernel.ReducedBounds)
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (uses : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Uses (build P hp r) cost) : Conclusion :=
  of_fourier (independent_of_segments estimates) build represent uses

end Subthree
