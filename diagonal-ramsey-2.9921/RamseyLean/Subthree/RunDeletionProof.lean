import Subthree.RunOrderedTests

/-! Discharge the graph hypothesis of the deletion reduction for every run. -/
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
variable {C : CountChoice R E} {J : JumpData d E Z}
variable {q k : ℕ} {j : Bool} {M t : ℝ} {B : Set (Fin k → Prefix.Space)}
variable {A : Set d.X}

theorem ThreePieces.deletion_tests (hs : R.ThreePieces E F Z) : R.DeletionTests E Z :=
  fun _ _ _ hg => hg.tests hs

theorem has_limit (R : Run P) : R.HasLimit :=
  R.hasLimit_of_deletion fun _ _ _ hs => hs.deletion_tests

end Subthree.Run
