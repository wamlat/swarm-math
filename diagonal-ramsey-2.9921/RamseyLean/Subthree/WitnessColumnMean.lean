import Subthree.WitnessSlotApprox

/-! Uniform asymptotics of the contribution of each selected pivot to the column entropy. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma slot_approx (l : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ r : Round R i,
      |d.triple i l law (d.slotCost i l r) - d.barM i * d.pivotJ l| ≤
        ε + d.slotLoss l (R.pwr i) := by
  filter_upwards [d.ready,d.good_rows,d.single_uniform l he] with i hi hq ht law hl r
  have hx := law.mean_mono fun v =>
    (d.σ i).mean_except (d.slotCost_error hi l r ht v)
  simp only [Weights.mean_add,Weights.mean_const,Weights.mean_right] at hx
  unfold triple Sampling.integral barM slotLoss
  rw [← Weights.mean_right,← law.mean_const ((d.σ i).mean (fun u => d.mass i u * d.pivotJ l)),← Weights.mean_sub]
  apply (Pivot.mean_abs _ _).trans
  apply le_trans _ (hx.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (add_le_add le_rfl (hq law hl)) (abs_nonneg _))))
  apply law.mean_mono
  intro v
  rw [← Weights.mean_sub]
  exact Pivot.mean_abs _ _

theorem colLog_mean (l : Bool) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ r : Round R i,
      |(experiment law).mean (d.colLog i l r) - d.barM i * d.pivotJ l| ≤ ε := by
  have hh := (((d.jointLoss_decay l).right (columnCap R)).add (d.slotLoss_decay l)).zero
  filter_upwards [d.slot_approx l (half_pos he),d.colLog_test l,
    (hh.comp R.pwr_limit).eventually (ge_mem_nhds (half_pos he))] with i hs ht hu law hl r
  apply (abs_sub_le _ _ _).trans ((add_le_add (ht law hl r) (hs law hl r)).trans _)
  change d.jointLoss l (R.pwr i)*columnCap R + d.slotLoss l (R.pwr i) ≤ ε/2 at hu
  linarith only [hu]


end DeletionWitness

end Subthree.Run
