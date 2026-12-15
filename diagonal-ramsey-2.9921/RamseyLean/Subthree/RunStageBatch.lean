import Subthree.RunRestrictedBatch

/-! After adding type labels the masked batch realizes all three stage readings exactly and has polynomial size. -/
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

theorem CountChoice.stage_batch (C : CountChoice R E) (h : q ≤ r) (T : Set (Fin k → Mark r))
    (j : Bool) (t M : ℝ) (m : ℕ) (L : Level R.Row) (S : Set (L.Label × L.Label)) (a : ℕ) :
    R.Represents (R.regularScore E) j t M (region L S)
      (C.selected j t M m (stageTuples C.lists h T a)) := by
  refine ⟨3*k+1,R.unionCap (C.sideList q false) m k,?_⟩
  filter_upwards [tuples_card C.lists q k R.pwr_limit (L.Label × Alphabet k a),
    delete_small (R := R) (S := C.sideList q false) rfl m k] with i hi hd
  let D := tupleTest C.lists h T a i
  let Y := fun u : Fin k → Pos C.lists q i => R.deleteAt (C.sideList q false) m i u
  refine ⟨R.rowBatch (R.regularScore E) j t i (D.restrict (L.tag i) S) Y,
    rowBatch_fits _ _ _ _ hi hd,fun z => ?_⟩
  rw [rowBatch_restrict]
  apply congrArg (Loeb.draws R.rowWeights i).mean
  funext w
  rw [show D.picks w = stageTuples C.lists h T a i w from tupleTest_picks ..]
  rfl

end Subthree.Run
