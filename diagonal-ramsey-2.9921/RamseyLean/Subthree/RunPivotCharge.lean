import Subthree.RunPivotEffect

/-! The logarithmic charge of a pivot product in both active colors and in the inactive blue case. -/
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

def weightPrice (s : Setting) (j : Bool) := if j then 1/s.w else s.u/s.w
def exponentR (R : Run P) (j : Bool) (i : ℕ) := if j then (R.x i).K.r else (R.x i).K.b
def exponentX (R : Run P) (j : Bool) (i : ℕ) := if j then (R.x i).K.x else (R.x i).K.y

lemma weightPrice_nn (s : Setting) (j : Bool) : 0 ≤ weightPrice s j := by
  cases j
  · exact div_nonneg s.hu s.hw.le
  · exact (one_div_pos.mpr s.hw).le

def Factor.charge (a : R.Factor j) (i : ℕ) (v : R.Tuple k i) :=
  logCost (R.columnWeights j i) (R.exponentR j i) (R.exponentX j i) (a.together i v)

def Factor.entropy (a : R.Factor j) (i : ℕ) (v : R.Row i) :=
  rowCost (R.columnWeights j i) (a.g i v)

theorem Factor.charge_active (a : R.Factor j) (k : ℕ)
    (h : Penalty (R.columnWeights j) R.pwr (R.exponentR j) (R.exponentX j) (weightPrice s j)) :
    InProb (R.sample k) (fun i v =>
      a.charge i v - weightPrice s j * ∑ l, a.entropy i (v l)) := by
  apply log_cost (k := k) (f := fun _ => a.g) (a₀ := fun _ => a.linear)
    (fun _ => a.expansion) h (fun _ => a.powers)
  filter_upwards [a.nn] with i hi
  exact fun _ => hi

theorem Factor.charge_prob (a : R.Factor j) (k : ℕ) :
    InProb (R.sample k) (fun i v =>
      a.charge i v - weightPrice s j * ∑ l, a.entropy i (v l)) := by
  cases j
  · rcases s.hu.eq_or_lt with h|h
    · apply InProb.of_energy
      simp [Weighted.energy,charge,logCost,exponentR,weightPrice,
        fun i => (R.x i).K.bzero.mpr h.symm,← h,Weights.mean_const]
    exact a.charge_active k (R.blue_penalty h)
  exact a.charge_active k R.red_penalty

end Subthree.Run
