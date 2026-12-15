import Subthree.WindowFree

/-! Independence from the uncoloured prefix counts suffices for both probabilistic conditions in the marked process. -/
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
variable {b : Bool → Space → ℝ}
variable (J : JumpData d E Z)

def JumpData.Independent :=
  ∀ᵐ u ∂d.ρ, J.paths.Independent (d.law E Z u) (Compare.pair J.model)

lemma JumpData.free (hi : J.Independent) : J.Free := by
  filter_upwards [hi,J.represents] with u hu hr
  intro hp n
  exact hp.free hu hr n (J.cover.measurable n)

lemma JumpData.removes (hi : J.Independent) : J.Removes := by
  intro j t k n
  filter_upwards [hi,J.represents,J.law] with u hu hr hp
  exact hp.removes hu hr n (J.cover.measurable n) j t.val k

theorem JumpData.process_of_independent (h : R.ThreePieces E F Z) (hi : J.Independent)
    (ht : J.Tests) : ∃ l : Marks d, l.Process E Z :=
  J.process h (J.free hi) (J.removes hi) ht

end Subthree.Run
