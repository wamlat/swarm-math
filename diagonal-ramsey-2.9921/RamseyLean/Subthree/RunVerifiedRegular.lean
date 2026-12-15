import Subthree.RunRecipeTests

/-! The two regular fields follow for every joint extension reading the selected entries with the prepared type sequence. -/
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

theorem ThreePieces.regular_fields (h : R.ThreePieces E F Z) (hd : d.prepared Z)
    (hp : r.prepared Z d.levels) (hv : r.visible d.levels)
    (hr : Reads r.left r.right (d.sample E Z) H) (l : Marks d) :
    (∀ᵐ u ∂d.ρ, Nonempty (Marginal.Laws l.model (d.law E Z u))) ∧
    (∀ᵐ u ∂d.ρ, 0 ≤ d.cov E Z u →
      Compare.Associated ((d.law E Z u).map (Compare.pair l.model))) :=
  h.recipe_comparison hd l hv hr (h.recipe_gaussian hp hr) (Recipes.orthogonal hr)
    (h.recipe_tests hp hr)

end Subthree.Run
