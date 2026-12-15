import Subthree.WitnessMaskedEntropy

/-! The distinguished pivot contributes a bounded test. The row mass cancels its normalizing denominator. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def slotCost (i : ℕ) (l : Bool) (r : Round R i) (v : Path R i) (u : R.Row i) (y : R.Col i) :=
  Sampling.block (slots R i) r v (fun t =>
    d.K i u t * (d.mask i l y * Ent.xlog (d.H i l t y)))

lemma slotCost_eq (hi : d.Ready i) (l : Bool) (r : Round R i) (v : Path R i)
    (u : R.Row i) (hu : 0 < (d.σ i).mass u) (y : R.Col i) :
    d.slotCost i l r v u y = d.mass i u * d.mask i l y *
      d.marked i l v u y r (fun t => log (d.H i l t y)) := by
  unfold slotCost marked Sampling.block
  rw [← Weights.mean_scale]
  apply Ent.eq_mean
  intro b _
  dsimp only
  rw [← d.mass_w hi _ u hu,Ent.xlog]
  ring

lemma slotCost_bound (i : ℕ) (l : Bool) (r : Round R i) (v : Path R i)
    (u : R.Row i) (y : R.Col i) : |d.slotCost i l r v u y| ≤ columnCap R := by
  unfold slotCost Sampling.block
  apply (Pivot.mean_abs _ _).trans
  apply (slots R i).mean_le
  intro b
  rw [abs_mul,abs_of_nonneg (d.K_range i u _).1]
  apply (mul_le_of_le_one_left (abs_nonneg _) (d.K_range i u _).2).trans
  rw [abs_mul,abs_of_nonneg (d.mask_mem i l y).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (d.mask_mem i l y).2).trans (d.single_bound i l _ y)

lemma slotCost_mean (i : ℕ) (l : Bool) (r : Round R i) (v : Path R i) (u : R.Row i) :
    (R.columnWeights l i).mean (d.slotCost i l r v u) =
      Sampling.block (slots R i) r v (fun t => d.K i u t * d.singleCharge i l t) := by
  unfold slotCost Sampling.block singleCharge
  rw [(R.columnWeights l i).mean_comm (slots R i)]
  simp only [Weights.mean_scale]


end DeletionWitness

end Subthree.Run
