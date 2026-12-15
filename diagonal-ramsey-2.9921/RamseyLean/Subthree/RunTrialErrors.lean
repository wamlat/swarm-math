import Subthree.RunExcessTests

/-! A mean square clipping estimate transfers the restricted matrix bound to the final multiplier. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}

variable {Q : R.RowMap i} {f g : R.Row i → R.Col i → ℝ}

lemma trial_error_eq (Q : R.RowMap i) (t : ℝ) (f g : R.Row i → R.Col i → ℝ) (j : Bool) :
    (projectedTrial Q t g).error j = (projectedTrial Q t f).error j +
      R.code j i (fun v y => g v y - f v y) := by
  have he : (fun v y => g v y - 1) = fun v y =>
      (f v y - 1) + (g v y - f v y) := by funext v y; ring
  have add (u z : R.Row i → R.Col i → ℝ) :
      R.code j i (fun v y => u v y + z v y) = R.code j i u + R.code j i z := by
    ext v y
    simp only [code,Frob.encode,Matrix.of_apply,Matrix.add_apply,mul_add]
  change R.code j i (fun v y => g v y - 1) - (t • Q) * R.code j i (R.normalized j i) = _
  rw [he,add,add_sub_right_comm]
  rfl

lemma trial_error_le (hf : Top ((projectedTrial Q t f).error j) ((R.pwr i:ℝ)^2) (ε/4))
    (hg : Mixed.err (R.rowWeights i) (R.columnWeights j i)
      (fun v y => g v y - f v y) ≤ ε/4) :
    Top ((projectedTrial Q t g).error j) ((R.pwr i:ℝ)^2) ε := by
  rw [trial_error_eq Q t f g j]
  rw [← encode_norm] at hg
  exact Top.mono (Top.add hf (Top.of_norm hg _)) le_rfl (by linarith)

end Subthree.Run
