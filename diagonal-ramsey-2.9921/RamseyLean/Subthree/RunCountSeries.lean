import Subthree.CountRepresentation

/-! Choose the actual count approximations for both colours with a geometric error guarantee. -/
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

def CountApproximation (R : Run P) (E : Projector R.Row)
    (D : Series R.rowWeights R.pwr) :=
  ∀ j, D.Approx j (R.readPiece E j)

theorem ThreePieces.count_series (h : R.ThreePieces E F Z) :
    ∃ D : Series R.rowWeights R.pwr, R.CountApproximation E D := by
  choose T _ ht using fun m => h.predict (Frob.blank R.Row R.pwr)
    (pow_pos (speed_pos m) 3)
  choose K hk he using fun m j => ht m j
  choose C hc using fun m j => count_span (hk m j)
  refine ⟨⟨C⟩,fun j m => ?_⟩
  filter_upwards [he m j] with i hi
  change (draws R.rowWeights i).mean
    (fun w => ((C m j).raw i w.1 w.2 - R.readPiece E j i w)^2) ≤ _
  rw [hc,R.readPiece_eq]
  have hx (w : Pair R.Row i) : (K m j i w.1 w.2 -
      flatten (R.kernel (R.part E j)) i w)^2 =
      (R.kernel (R.part E j) i w.1 w.2 - K m j i w.1 w.2)^2 :=
    sub_sq_comm _ _
  simp_rw [hx]
  exact (Wick.squared_mean (R.rowWeights i)
    (fun w v => (R.kernel (R.part E j) i w v - K m j i w v)^2)).le.trans hi.le

end Subthree.Run
