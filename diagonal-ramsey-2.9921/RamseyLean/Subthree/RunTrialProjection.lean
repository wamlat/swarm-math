import Subthree.RunTrialFactor

/-! A row projection capturing the complement of the count piece gives the required action at every tilt in the unit interval. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}


variable {E : Projector R.Row}

def regularScore (R : Run P) (E : Projector R.Row) (j : Bool) : R.Scores :=
  R.kernel (R.part E.complement j)

lemma regular_split (R : Run P) (E : Projector R.Row) (j : Bool) (i : ℕ) (v w : R.Row i) :
    R.kernel (R.part E j) i v w + R.regularScore E j i v w = R.overlapScore j i v w :=
  R.kernel_sum E j i v w

def capture (R : Run P) (E : Projector R.Row) (j : Bool) (i : ℕ) (Q : R.RowMap i) :=
  ‖(R.overlap j).rep.val i * Q - (R.part E.complement j).rep.val i‖

def projectedTrial (Q : R.RowMap i) (t : ℝ) (g : R.Row i → R.Col i → ℝ) : R.Trial i :=
  ⟨g,t • Q⟩

lemma projected_op {Q : R.RowMap i} (hq : IsProj Q) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (g : R.Row i → R.Col i → ℝ) : Op ((projectedTrial Q t g).D) 1 :=
  Op.weaken (Op.smul hq.bound t) (by rw [abs_of_nonneg ht.1,mul_one]; exact ht.2)

lemma projected_action {Q : R.RowMap i} (hq : IsProj Q) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (g : R.Row i → R.Col i → ℝ) (E : Projector R.Row) (j : Bool) :
    (projectedTrial Q t g).distance j (fun i v w => t * R.regularScore E j i v w) ≤
      R.capture E j i Q := by
  unfold Trial.distance projectedTrial squareCode regularScore capture
  rw [encode_smul,R.kernel_encode,R.overlap_rep]
  change ‖_ * (t • Q)ᵀ - _‖ ≤ _
  rw [Matrix.transpose_smul,hq.symm,Matrix.mul_smul,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

end Subthree.Run
