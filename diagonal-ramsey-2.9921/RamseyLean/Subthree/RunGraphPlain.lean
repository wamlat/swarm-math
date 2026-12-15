import Subthree.RunGraphQuote

/-! The three unmasked tests of Section 26 in the notation of the reduction. Only the single and mixed tests need a regular tilt. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}
variable {T : R.Scores} {b c d M : ℝ}
  {A : R.Factor true} {B : R.Factor false}
  {v : ∀ i, R.Tuple k i} {K : R.Scores}
  {σ : ∀ i, Weights (R.Tuple k i)} {D t : ℝ}
open Averaging
variable {H : ∀ k i, R.Tuple k i → Prop}

variable {q : Option Bool} {m : Ramsey.Mode} {G : Bool → R.Scores}


def Tilt (R : Run P) (G : Bool → R.Scores) (j : Bool) (t b : ℝ) :=
  R.Realizes j (fun i w v => t * G j i w v) b

lemma tilt_zero (G : Bool → R.Scores) (j : Bool) : R.Tilt G j 0 0 := by
  unfold Tilt
  simp only [zero_mul]
  exact R.constant_realizes j

theorem both_plain (G : Bool → R.Scores) (hm : 1 ≤ M) :
    R.PlainAt G .both M R.jointPrice U := by
  apply RectangleBound.plain _ rfl
  exact R.both_rectangles hm

theorem Tilt.single (h : R.Tilt G j t b) (hm : 1 ≤ M) :
    R.PlainAt G (.single j t) M (exp (weightPrice s j*b)) U := by
  apply RectangleBound.plain _ rfl
  exact Realizes.single h hm

theorem Tilt.mixed (j : Bool) (h : R.Tilt G (!j) t b) (hm : 1 ≤ M) :
    R.PlainAt G (.mixed j t) M (R.edgePrice j*exp (weightPrice s (!j)*b)) U := by
  apply RectangleBound.plain _ rfl
  exact Realizes.mixed j h hm

theorem overlap_plain (G : Bool → R.Scores) (j : Bool) (hm : 1 ≤ M) :
    R.PlainAt G (.mixed j 0) M (R.edgePrice j) U := by
  simpa only [mul_zero,exp_zero,mul_one] using Tilt.mixed j (tilt_zero G (!j)) hm

end Subthree.Run
