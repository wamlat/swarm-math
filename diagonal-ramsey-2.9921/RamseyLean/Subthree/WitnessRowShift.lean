import Subthree.WitnessRowProduct

/-! Remove a partial row product against any bounded observable of the path and row. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def rowLoss (n : ℕ) := d.smallProduct n + eps n ^ 30

lemma rowLoss_decay : Rapid d.rowLoss :=
  d.smallProduct_decay.add ((eps_degree 30).rapid (by norm_num))

lemma row_product_mean :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ S,
      (law.mean fun v => (d.σ i).mean fun u => |d.rowProduct i v S u - 1|) ≤
        d.rowLoss (R.pwr i) := by
  filter_upwards [R.pwr_limit.eventually d.narrow,d.good_rows] with i hs hg law hl S
  apply (law.mean_mono fun v => (d.σ i).mean_mono (d.rowProduct_bound hs v S)).trans
  simp only [Weights.mean_add,Weights.mean_const]
  exact add_le_add le_rfl (hg law hl)

theorem shift_rows :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ S (f : Path R i → R.Row i → ℝ) (b : ℝ), 0 ≤ b →
      (∀ v u, |f v u| ≤ b) →
      |(law.mean fun v => (d.σ i).mean fun u => d.rowProduct i v S u*f v u) -
       (law.mean fun v => (d.σ i).mean (f v))| ≤ d.rowLoss (R.pwr i)*b := by
  filter_upwards [d.row_product_mean] with i h law hl S f b hb hf
  apply le_trans _ (mul_le_mul_of_nonneg_right (h law hl S) hb)
  rw [← Weights.mean_sub,← Weights.mean_right]
  apply (Pivot.mean_abs _ _).trans
  apply law.mean_mono
  intro v
  rw [← Weights.mean_sub,← Weights.mean_right]
  apply (Pivot.mean_abs _ _).trans
  apply (d.σ i).mean_mono
  intro u
  rw [← sub_one_mul,abs_mul]
  exact mul_le_mul_of_nonneg_left (hf v u) (abs_nonneg _)


end DeletionWitness

end Subthree.Run
