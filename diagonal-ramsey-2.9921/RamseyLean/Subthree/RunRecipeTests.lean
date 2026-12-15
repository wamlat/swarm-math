import Subthree.LoebRationalSquares

/-! All finite blocks obey the full real square tests on one common set of conditional laws. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}
open ProbabilityTheory Compare
variable {d : JointSample R}
variable {r : Recipes R F} {H : r.Index → d.Ω → ℝ}

theorem ThreePieces.recipe_tests (h : R.ThreePieces E F Z)
    (hp : r.prepared Z d.levels) (hr : Reads r.left r.right (d.sample E Z) H) :
    ∀ᵐ u ∂d.ρ, ∀ n j,
      SquareTests (d.law E Z u) (fun i => H (r.pick n j i)) (d.quad j) := by
  apply ae_all_iff.mpr
  intro n
  apply ae_all_iff.mpr
  intro j
  have hs := ae_all_iff.mpr fun c : (r.D n j).A → ℚ =>
    h.conditional_sign hr j (fun i => (c i : ℝ)) (r.pick n j)
  filter_upwards [hs,h.recipe_gaussian hp hr,h.regular_lp d] with u hu hg hl
  have ht : Family (d.law E Z u) (fun i => H (r.pick n j i)) :=
    hg.take fun i => .inr (r.pick n j i)
  exact rational_squares ht (hl j).2 hu

end Subthree.Run
