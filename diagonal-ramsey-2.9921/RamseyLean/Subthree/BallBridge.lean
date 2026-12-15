import Subthree.ShellCurvature

/-! The Gaussian ball inequality and its application to the regular
cost. This leaves the scalar rank tests, independent expectation
bounds and graph limit inputs in the Ramsey implication. -/
noncomputable section
namespace Subthree
open Regular Numeric Marginal

namespace Regular

theorem Box.level_input : Box.LevelInput := by
  apply Box.level_of_optimal
  intro m C S d h
  exact ⟨S.level,S.balanced h,S.negative h⟩

theorem gaussian_balls : Balls gammaFamily :=
  Box.of_surface (Box.from_level Box.level_input)

theorem scalar_fees (tests : Tests gammaFamily normalBell) : Fees cost :=
  checked_fees gaussian_balls tests

end Regular

theorem of_scalar_tests (fourier : FourierBounds) (tests : Tests gammaFamily normalBell)
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (uses : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Uses (build P hp r) cost) : Conclusion :=
  of_level_tests fourier Box.level_input tests build represent uses

end Subthree
