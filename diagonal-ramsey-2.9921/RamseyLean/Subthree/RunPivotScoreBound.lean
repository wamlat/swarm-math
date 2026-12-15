import Subthree.RunPivotEntropy

/-! Every score realized by a graph factor has bounded second moment. -/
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

lemma overlap_code_bound (R : Run P) (j : Bool) :
    Bounded (fun i => ‖R.squareCode i (R.overlapScore j i)‖) := by
  have h := (R.overlap j).rep.controlled
  unfold Controlled at h
  simp only [R.overlap_rep] at h
  exact h

lemma Factor.Matches.code_bound {a : R.Factor j} (h : a.Matches S) :
    Bounded (fun i => ‖R.squareCode i (S i)‖) := by
  have ht := (R.overlap_code_bound j).add (of_limit h)
  apply ht.mono
  filter_upwards [a.contraction] with i hi
  rw [abs_of_nonneg (norm_nonneg _)]
  let X := R.squareCode i (R.overlapScore j i)
  let Y := R.squareCode i (S i)
  have hd := Op.right (Op.transpose hi zero_le_one) zero_le_one X
  rw [one_mul] at hd
  change ‖Y‖ ≤ ‖X‖ + ‖X * (a.D i)ᵀ - Y‖
  rw [norm_sub_rev]
  exact (norm_le_insert' Y (X * (a.D i)ᵀ)).trans (add_le_add_left hd _)

lemma Factor.Matches.second {a : R.Factor j} (h : a.Matches S) :
    Bounded (fun i => (R.rowWeights i).mean fun v => (R.rowWeights i).mean fun w =>
      S i w v ^ 2) := by
  have he (i : ℕ) : (R.rowWeights i).mean (fun v => (R.rowWeights i).mean fun w =>
      S i w v ^ 2) = ‖R.squareCode i (S i)‖ * ‖R.squareCode i (S i)‖ := by
    rw [← sq,squareCode,encode_norm,Mixed.err,Weights.mean_comm]
  simp only [he]
  exact h.code_bound.mul h.code_bound

end Subthree.Run
