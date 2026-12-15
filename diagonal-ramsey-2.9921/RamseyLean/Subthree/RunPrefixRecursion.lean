import Subthree.BiasLimit

/-! The recurrence is tested against the whole joint family of Gaussian coordinates, with both colours on the same sample. -/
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
open Frob.Prefix
variable {D : Series R.rowWeights R.pwr} {V : Paths d.Ω}
variable {r : Recipes R F} {H : r.Index → d.Ω → ℝ}
  {b : Bool → Prefix.Space → ℝ}

def Recipes.Recurs (r : Recipes R F) (E Z : Projector R.Row) (V : Paths d.Ω)
    (H : r.Index → d.Ω → ℝ) :=
  ∀ᵐ u ∂d.ρ, ∀ s, Bias.Recurs (d.law E Z u) (Prefix.counts V.data s) (Sum.elim d.gauss H)

lemma JointSample.regular_coords (d : JointSample R) (hb : ∀ j, Measurable (b j)) :
    Compare.pair (d.model hb) = coords (d.gauss + d.quad) := by
  funext ω
  apply Prod.ext
  · exact (add_sub_cancel (d.gauss true ω) (ω.1.2.2 true)).symm
  · exact (add_sub_cancel (d.gauss false ω) (ω.1.2.2 false)).symm

end Subthree.Run
