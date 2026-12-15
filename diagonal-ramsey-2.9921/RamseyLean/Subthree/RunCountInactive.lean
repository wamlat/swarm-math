import Subthree.CountHistory

/-! If the second colour is inactive, domination by the zero overlap forces every projected vector to vanish. -/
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

lemma inactive_vector (R : Run P) (E : Projector R.Row) (h : s.u = 0) (i : ℕ)
    (w : R.Row i) : R.pieceVectors E false i w = 0 := by
  have hh := (R.piece_order E false i).diag_nonneg (i := w)
  have hz : (R.x i).X false w w = 0 := by
    simp only [State.X,Weighted.gram_eq,(R.x i).inactive_zero h,zero_mul,Weights.mean_const,
      zero_div]
  rw [_root_.Matrix.sub_apply,_root_.Matrix.of_apply,_root_.Matrix.of_apply,hz,
    Tensor.kernel,real_inner_self_eq_norm_sq] at hh
  exact norm_eq_zero.mp (by nlinarith [sq_nonneg ‖R.pieceVectors E false i w‖])

lemma inactive_piece (R : Run P) (E : Projector R.Row) (h : s.u = 0) (i : ℕ)
    (w : Pair R.Row i) : R.readPiece E false i w = 0 := by
  change ⟪R.pieceVectors E false i w.1,R.pieceVectors E false i w.2⟫ = _
  rw [R.inactive_vector E h,inner_zero_left]

end Subthree.Run
