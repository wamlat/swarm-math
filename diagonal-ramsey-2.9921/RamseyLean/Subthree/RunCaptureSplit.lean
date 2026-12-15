import Subthree.RecoveryQuadratic

/-! The exact two positive pieces of the regular part and the remaining count error in the projection estimate. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}

lemma regular_parts (h : R.ThreePieces E F Z) (j : Bool) (i : ℕ) :
    (R.part E.complement j).rep.val i =
      (R.part F j).rep.val i + (R.part Z j).rep.val i := by
  change (R.pwr i:ℝ)⁻¹ • (R.part E.complement j).T i =
    (R.pwr i:ℝ)⁻¹ • (R.part F j).T i + (R.pwr i:ℝ)⁻¹ • (R.part Z j).T i
  rw [← smul_add]
  apply congrArg
  apply add_left_cancel (a := (R.part E j).T i)
  rw [part_sum,← overlap_formula,← add_assoc,part,part,part,(h.2 j).split.pieces (R.overlap_positive j)]

lemma projection_error_le (R : Run P) (E : Projector R.Row) (j : Bool) (i : ℕ)
    (Q : R.RowMap i) :
    R.capture E j i Q ≤ ‖(R.part E j).rep.val i * Q‖ +
      ‖(R.part E.complement j).rep.val i - (R.part E.complement j).rep.val i*Q‖ := by
  have he : (R.part E j).rep.val i + (R.part E.complement j).rep.val i =
      (R.overlap j).rep.val i := by
    change (R.pwr i:ℝ)⁻¹ • (R.part E j).T i + (R.pwr i:ℝ)⁻¹ • (R.part E.complement j).T i =
      (R.pwr i:ℝ)⁻¹ • (R.overlap j).T i
    rw [← smul_add,part_sum,overlap_formula]
  rw [capture,← he,Matrix.add_mul,add_sub_assoc,norm_sub_rev ((R.part E.complement j).rep.val i)]
  exact norm_add_le _ _

end Subthree.Run
