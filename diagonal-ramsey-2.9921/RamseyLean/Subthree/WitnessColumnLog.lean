import Subthree.WitnessSlotCost

/-! After averaging away all but one block, the column entropy at the distinguished pivot is a bounded test on that block. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def colLog (i : ℕ) (l : Bool) (r : Round R i) (x : Outcome R i) :=
  d.A i x * (R.columnWeights l i).mean
    (fun y => d.column i l x y * log (d.H i l (pick x r) y))

lemma colLog_eq (hi : d.Ready i) (l : Bool) (law : Weights (Path R i)) (r : Round R i) :
    (experiment law).mean (d.colLog i l r) =
      d.triple i l law (fun v u y =>
        d.partialWeight i l (univ.erase r) v u y * d.slotCost i l r v u y) := by
  rw [experiment,joint_mean]
  apply Ent.eq_mean
  intro v _
  unfold colLog A
  simp only [← Weights.mean_right (d.σ i),← Weights.mean_scale (R.columnWeights l i)]
  rw [(choices R i).mean_comm (d.σ i)]
  apply Ent.eq_mean
  intro u hu
  rw [(choices R i).mean_comm (R.columnWeights l i)]
  apply Ent.eq_mean
  intro y _
  have he := d.conditional_marked i l v u y r (fun t => log (d.H i l t y))
  simp only [← mul_assoc]
  rw [he,d.slotCost_eq hi l r v u hu,goodMass,partialWeight]
  ring

lemma colLog_test (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ r : Round R i,
      |(experiment law).mean (d.colLog i l r) - d.triple i l law (d.slotCost i l r)| ≤
        d.jointLoss l (R.pwr i) * columnCap R := by
  filter_upwards [d.ready,d.test_product l] with i hi ht law hl r
  rw [d.colLog_eq hi]
  apply ht law hl _ _ _ (by unfold columnCap; positivity)
  exact law.mean_le fun v => (d.σ i).mean_le fun u => (R.columnWeights l i).mean_le fun y =>
    sq_le_sq.mpr ((d.slotCost_bound i l r v u y).trans (le_abs_self _))


end DeletionWitness

end Subthree.Run
