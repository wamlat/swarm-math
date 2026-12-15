import Subthree.PivotHistoryBudget

/-! At the starting maximum, arbitrary products in both colors pay for all rows without any clique condition. -/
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
  {v : ∀ i, R.Tuple k i} {G J : ∀ i, R.Row i → ℝ}

lemma paid_start (A : R.Factor true) (B : R.Factor false) (k : ℕ) :
    ∀ᶠ i in U, ∀ v : R.Tuple k i, 0 < A.mass i v → 0 < B.mass i v →
      Paid A B 0 i v (fun _ => 1) := by
  filter_upwards [A.together_nn k,B.together_nn k] with i ha hb v hz hm
  let x := R.x i
  have hh := x.history_budget (ha v) (hb v) hz hm (Walk.stop x.Y x.Z)
    (revise_allowed x.witness.top.left _ _) (revise_allowed x.witness.top.right _ _)
  simp only [survival_self,Scale.historyPrice,Nat.cast_zero,mul_zero,add_zero,zero_div] at hh
  unfold Paid
  rw [mul_zero]
  exact hh

end Subthree.Run
