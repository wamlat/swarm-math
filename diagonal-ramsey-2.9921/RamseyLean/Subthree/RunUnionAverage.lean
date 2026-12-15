import Subthree.RunUnionEnvelope

/-! The masked graph averages converge on every internal event under the same ultrafilter as the joint data. -/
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

lemma CountChoice.union_square (C : CountChoice R E)
    (j : Bool) (t : ℝ) (hm : 1 ≤ M) (h : q ≤ r) (m : ℕ)
    (T : Set (Fin k → Mark r)) (z : Reading) :
    Square (Loeb.draws R.rowWeights) (C.orderedUnion j t M h m T z) := by
  apply (C.majorant_square j t M q m k).dom
  filter_upwards [C.union_bound j t hm h m T] with i hi w
  exact (hi w z).trans (le_abs_self _)

theorem CountChoice.GraphJumps.union_average (a : C.GraphJumps J) (j : Bool)
    (t : ℝ) (hm : 1 ≤ M) (h : q ≤ r) (m : ℕ)
    (T : Set (Fin k → Mark r)) (H : Event (Pair R.Row)) (z : Reading) :
    Tendsto (fun i => R.averageOn H (C.orderedUnion j t M h m T) i z) U
      (𝓝 (C.report J j t M q m (Loeb.lift H) ((heads r) ⁻¹' T) z)) :=
  (a.union_limit j t hm h m T z).on_event (C.union_square j t hm h m T z) H

end Subthree.Run
