import Subthree.PrefixStageAgreement

/-! The graph supplies admissible finite selections at every fixed stage. -/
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
variable {A : Set (Point (Pair R.Row))}
variable {r : ℕ} {h : q ≤ r} {T : Set (Fin k → Mark r)} {z : Reading}

theorem CountChoice.stages (C : CountChoice R E) (h : q ≤ r) (T : Set (Fin k → Mark r)) :
    C.Stages h T (stageTuples C.lists h T) := by
  refine ⟨stage_card _ _ _,fun a => ?_⟩
  filter_upwards [(Labels.pairLevel_zero.comp R.pwr_limit).eventually
    (ge_mem_nhds (Labels.radius_pos a))] with i hi w hw
  exact stage_agrees h T hi hw

end Subthree.Run
