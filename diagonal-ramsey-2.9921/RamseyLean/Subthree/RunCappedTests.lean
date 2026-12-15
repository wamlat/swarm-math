import Subthree.RunCliquePower

/-! Bounded pair kernels with and without the open edge condition. -/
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

def capped (R : Run P) (S : R.Scores) (M : ℝ) (i : ℕ) (w v : R.Row i) :=
  min M (exp (S i w v))

def edgeCap (R : Run P) (j : Bool) (S : R.Scores) (M : ℝ) (i : ℕ) (w v : R.Row i) :=
  if (R.x i).C.Adj j w.val v.val then R.capped S M i w v else 0

lemma capped_range (S : R.Scores) (h : 0 ≤ M) : R.InRange (R.capped S M) M :=
  fun _ _ _ => ⟨le_min h (exp_pos _).le,min_le_left _ _⟩

lemma edgeCap_range (j : Bool) (S : R.Scores) (h : 0 ≤ M) : R.InRange (R.edgeCap j S M) M := by
  intro i w v
  unfold edgeCap
  split
  · exact capped_range S h i w v
  · exact ⟨le_rfl,h⟩

lemma edgeCap_le (j : Bool) (S : R.Scores) (M : ℝ) (i : ℕ) (w v : R.Row i) :
    R.edgeCap j S M i w v ≤ exp (S i w v) := by
  unfold edgeCap
  split
  · exact min_le_right _ _
  · exact (exp_pos _).le

lemma edgeCap_support (j : Bool) (S : R.Scores) (M : ℝ) :
    R.OnEdges j (R.edgeCap j S M) := fun _ _ _ h => ite_eq_right h

end Subthree.Run
