import Subthree.WitnessMaskedColumn

/-! Deleting the specified columns costs a bounded amount against a centered row. The first estimate also applies to bounded entropy tests. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma mask_error (i : ℕ) (l : Bool) {f : R.Col i → ℝ} {a : ℝ} (hf : ∀ y, |f y| ≤ a) :
    |(R.columnWeights l i).mean (fun y => d.mask i l y * f y) -
      (R.columnWeights l i).mean f| ≤ a * d.removed i l := by
  rw [abs_sub_comm,← Weights.mean_sub,removed,← Weights.mean_scale]
  apply (Pivot.mean_abs _ _).trans
  apply (R.columnWeights l i).mean_mono
  intro y
  rw [← one_sub_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr (d.mask_mem i l y).2),mul_comm]
  exact mul_le_mul_of_nonneg_right (hf y) (sub_nonneg.mpr (d.mask_mem i l y).2)

def constantLoss := 2/R.c * d.M

lemma constantLoss_nn : 0 ≤ d.constantLoss :=
  mul_nonneg (div_nonneg (by norm_num) R.hc.le) d.M_nn

lemma masked_row (l : Bool) : ∀ᶠ i in U, ∀ u,
    |(R.columnWeights l i).mean (fun y => d.mask i l y * (R.x i).entries l u y)| ≤
      d.constantLoss := by
  filter_upwards [d.ready,R.matrix_input l] with i hi h u
  have he := d.mask_error i l (h.size u)
  rw [R.graph_centred,sub_zero,mul_assoc,mul_comm (R.pwr i:ℝ)] at he
  exact he.trans (mul_le_mul_of_nonneg_left (d.removed_le hi l)
    (div_nonneg (by norm_num) R.hc.le))


end DeletionWitness

end Subthree.Run
