import Subthree.WitnessHistory

/-! From retained signed action to the exact multiplier of the graph history. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma gain_exp {x : Outcome R i} {u : R.Row i} (hn : 16 ≤ (R.pwr i:ℝ))
    (hk : 2 ≤ (rounds (R.pwr i):ℝ)) (hr : d.Retain i x u) (l : Bool) :
    exp (d.rowAction i l x u - 2/rounds (R.pwr i) * |d.rowAction i l x u| - 8) ≤
      (R.x i).gain l (d.column i l x) u := by
  have h : |d.rowAction i l x u| ≤ d.absAction i x u := by
    unfold absAction
    by_cases he : l = d.j
    · rw [he]
      exact le_add_of_nonneg_right (abs_nonneg _)
    have ht : l = !d.j := by
      revert he
      cases l <;> cases d.j <;> decide
    rw [ht]
    exact le_add_of_nonneg_left (abs_nonneg _)
  exact Growth.normalized_bump hn hk (hr.1 l)
    ((mul_le_mul_of_nonneg_left h (eps_pos (Nat.cast_pos.mp (R.pwr_pos i))).le).trans hr.2)

lemma net_exp {x : Outcome R i} {u : R.Row i} (hn : 16 ≤ (R.pwr i:ℝ))
    (hk : 2 ≤ (rounds (R.pwr i):ℝ)) (hr : d.Retain i x u) (hw : d.W i x u ≠ 0) :
    exp (d.net i x u) ≤ d.histGain i x u := by
  rw [histGain,d.row_survives hw,one_mul]
  have ht := mul_le_mul (d.gain_exp hn hk hr true) (d.gain_exp hn hk hr false)
    (exp_pos _).le (Pivot.bump_nn _ _)
  rw [← exp_add] at ht
  apply le_trans _ ht
  rw [exp_le_exp,net,totalAction,absAction]
  cases d.j <;> simp only [Bool.not_true,Bool.not_false] <;> exact le_of_eq (by ring)


end DeletionWitness

end Subthree.Run
