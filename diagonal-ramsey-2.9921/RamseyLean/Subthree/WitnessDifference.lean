import Subthree.GrowthTolerance

/-! The masked response differs from the tilted overlap by a single signed column test. The test has the same uniform bound in both colors. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def diff (i : ℕ) (l : Bool) (v : R.Row i) (y : R.Col i) :=
  d.mask i l y * (R.bias d.j d.t l i v y - d.theta l * R.normalized l i v y)

lemma deviation_nn (R : Run P) (i : ℕ) : 0 ≤ deviationCost R.c (R.pwr i) :=
  add_nonneg (mul_nonneg (one_div_pos.mpr R.hc).le (R.error_nn i)) (R.error_nn i)

lemma diff_le (i : ℕ) (l : Bool) (v : R.Row i) (y : R.Col i) :
    |d.diff i l v y| ≤ deviationCost R.c (R.pwr i) := by
  rw [diff,abs_mul,abs_of_nonneg (d.mask_mem i l y).1]
  apply (mul_le_of_le_one_left (abs_nonneg _) (d.mask_mem i l y).2).trans
  rw [bias,← show d.theta l = mixing d.j d.t l from rfl,← mul_sub,abs_mul,
    abs_of_nonneg (d.theta_mem l).1]
  exact (mul_le_of_le_one_left (abs_nonneg _) (d.theta_mem l).2).trans
    (R.restricted_error l i v y)

lemma difference_eq (i : ℕ) (l : Bool) (u v : R.Row i) :
    d.response i l (d.mask i l) u v - d.theta l * R.maskedX i (d.masks i) l u v =
      Ent.action (R.columnWeights l i) ((R.x i).entries l) (d.diff i l v) u := by
  rw [response,Ent.masked,maskedX,Weighted.masked_mean,div_eq_mul_inv,
    ← Weights.mean_right,← Weights.mean_scale,← Weights.mean_sub]
  apply Ent.eq_mean
  intro y _
  dsimp only [diff,mask,normalized]
  split <;> ring


end DeletionWitness

end Subthree.Run
