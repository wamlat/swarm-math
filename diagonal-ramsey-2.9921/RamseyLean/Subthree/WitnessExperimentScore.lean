import Subthree.WitnessMarked

/-! The final lower estimate of the product lemma for the actual shorter-clique law. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def rowAction (i : ℕ) (l : Bool) (x : Outcome R i) :=
  Ent.action (R.columnWeights l i) ((R.x i).entries l) (d.column i l x)

def rowScore (i : ℕ) (l : Bool) (x : Outcome R i) :=
  (d.σ i).mean fun u => d.W i x u * d.rowAction i l x u

lemma experiment_score (i : ℕ) (l : Bool) (law : Weights (Path R i)) :
    (experiment law).mean (d.rowScore i l) =
      d.pathTest i l law (d.mask i l) (d.whole i l) := by
  rw [experiment,joint_mean]
  apply Ent.eq_mean
  intro v _
  unfold rowScore rowAction Ent.action
  rw [(choices R i).mean_comm (d.σ i)]
  apply Ent.eq_mean
  intro u _
  simp only [← Weights.mean_scale (R.columnWeights l i)]
  rw [(choices R i).mean_comm (R.columnWeights l i)]
  apply Ent.eq_mean
  intro y _
  have he := d.conditional i l v u y
  calc
    _ = (R.x i).entries l u y * (choices R i).mean
        (fun a => d.W i (v,a) u * d.column i l (v,a) y) := by
      rw [← Weights.mean_scale]
      exact Ent.eq_mean _ fun a _ => by ring
    _ = _ := by rw [he,Sampling.weight]; ring

theorem experiment_lower (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      rounds (R.pwr i) * d.profit i l - d.constantLoss - d.productError l (R.pwr i) ≤
        (experiment law).mean (d.rowScore i l) := by
  filter_upwards [d.product_lower l] with i h law hl
  rw [d.experiment_score]
  exact h law hl


end DeletionWitness

end Subthree.Run
