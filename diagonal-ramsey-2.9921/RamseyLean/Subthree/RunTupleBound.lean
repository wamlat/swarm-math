import Subthree.PivotDrawsSecond

/-! Control the second moment of the sum of the scores without imposing independence on the chosen tuple law. -/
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

def scoreEnergy (R : Run P) (S : R.Scores) (i : ℕ) (v : R.Tuple k i) :=
  Weighted.energy (R.rowWeights i) (R.totalScore S i v)

lemma scoreEnergy_nn (R : Run P) (S : R.Scores) (i : ℕ) (v : R.Tuple k i) :
    0 ≤ R.scoreEnergy S i v := Weighted.energy_nn _ _

theorem Factor.Matches.score_bound {a : R.Factor j} (h : a.Matches S) (k : ℕ) :
    Bounded (fun i => (R.sample k i).mean (R.scoreEnergy S i)) := by
  have hk : Bounded (fun _ => (k:ℝ)) := of_limit tendsto_const_nhds
  have ht : Bounded (fun _ => (2:ℝ)) := of_limit tendsto_const_nhds
  apply (ht.mul (hk.mul (hk.mul h.second))).mono
  filter_upwards with i
  rw [abs_of_nonneg ((R.sample k i).mean_nonneg (R.scoreEnergy_nn S i))]
  exact draws_second (R.rowWeights i) (R.rowWeights i) (S i) k

theorem Factor.Matches.dominated {a : R.Factor j} (h : a.Matches S)
    {σ : ∀ i, Weights (R.Tuple k i)} {D : ℝ}
    (hd : ∀ᶠ i in U, Ent.Density (σ i) (R.sample k i) D) :
    Bounded (fun i => (σ i).mean (R.scoreEnergy S i)) := by
  apply ((of_limit (tendsto_const_nhds (x := exp D))).mul (h.score_bound k)).mono
  filter_upwards [hd] with i hi
  rw [abs_of_nonneg ((σ i).mean_nonneg (R.scoreEnergy_nn S i))]
  unfold Weights.mean
  rw [mul_sum]
  refine sum_le_sum fun v _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hi.bound _) (R.scoreEnergy_nn S i v)

end Subthree.Run
