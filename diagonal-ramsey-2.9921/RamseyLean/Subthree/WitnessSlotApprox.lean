import Subthree.WitnessSlotMass

/-! Compare the entropy at one pivot to the limit, keeping explicit track of the row failure probability. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma slotCost_error (hi : d.Ready i) {ε : ℝ} (l : Bool) (r : Round R i)
    (he : ∀ t, |d.singleCharge i l t - d.pivotJ l| ≤ ε) (v : Path R i)
    (u : R.Row i) (hu : 0 < (d.σ i).mass u) :
    |(R.columnWeights l i).mean (d.slotCost i l r v u) - d.mass i u * d.pivotJ l| ≤
      ε + (eps (R.pwr i)^2 + hit (¬ d.Good i v u)) * |d.pivotJ l| := by
  apply (abs_sub_le _ (d.slotMass i r v u * d.pivotJ l) _).trans
  apply add_le_add
  · rw [d.slotCost_mean]
    unfold slotMass Sampling.block
    rw [← Weights.mean_right,← Weights.mean_sub]
    apply (Pivot.mean_abs _ _).trans
    apply (slots R i).mean_le
    intro b
    dsimp only
    rw [← mul_sub,abs_mul,abs_of_nonneg (d.K_range i u _).1]
    exact (mul_le_of_le_one_left (abs_nonneg _) (d.K_range i u _).2).trans (he _)
  rw [← sub_mul,abs_mul]
  exact mul_le_mul_of_nonneg_right (d.slotMass_error hi r v u hu) (abs_nonneg _)

def slotLoss (l : Bool) (n : ℕ) := (eps n ^ 2 + eps n ^ 30)*|d.pivotJ l|

lemma slotLoss_decay (l : Bool) : Rapid (d.slotLoss l) :=
  (((eps_degree 2).rapid (by norm_num)).add ((eps_degree 30).rapid (by norm_num))).right _


end DeletionWitness

end Subthree.Run
