import Subthree.RunDeletionShift

/-! All ordered deletions of a fixed length and threshold satisfy one bound, even for labels that are not leaders. -/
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

def CountChoice.maskCap (C : CountChoice R E) (t : ℝ) (q m k : ℕ) :=
  R.deletedShift t (R.unionCap (C.sideList q false) m k)

lemma CountChoice.maskCap_nn (C : CountChoice R E) (t : ℝ) (q m k : ℕ) :
    0 ≤ C.maskCap t q m k := by
  have hp := (high_cap (R := R) (S := C.sideList q false) rfl true m).1
  unfold maskCap deletedShift unionCap
  positivity

lemma CountChoice.actual_bound (C : CountChoice R E) (j : Bool) (t : ℝ) (q m k : ℕ) :
    ∀ᶠ i in U, ∀ (w : Pair R.Row i) (a : Fin k → Pos C.lists q i),
      |C.actual j t q m i w a| ≤ |C.inputScore j t i w| + C.maskCap t q m k := by
  filter_upwards [R.masked_shift (R.regularScore E) j t,
    delete_small (R := R) (S := C.sideList q false) rfl m k] with i hi hu w a
  exact hi _ _ (hu a) w.1 w.2

end Subthree.Run
