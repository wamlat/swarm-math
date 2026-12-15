import Subthree.BulkSeparate

/-! Uniform bounds for the two separated multipliers in the correction term. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


def crossRow (i : ℕ) (v u : R.Row i) := 2*d.K i u v - d.mass i u

def crossCol (i : ℕ) (l : Bool) (g : R.Col i → ℝ) (v : R.Row i) (y : R.Col i) :=
  g y * d.base i l y * R.bias d.j d.t l i v y

lemma cross_row (i : ℕ) (v u : R.Row i) : |d.crossRow i v u| ≤ 2 := by
  have ha := d.K_range i u v
  have hb := d.mass_range i u
  rw [crossRow,abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2]

lemma cross_col {g : R.Col i → ℝ} (hg : d.Supported i l g)
    (h : ∀ y, g y ∈ Set.Icc (0:ℝ) 1) (v : R.Row i) (y : R.Col i) :
    |d.crossCol i l g v y| ≤ (eps (R.pwr i))^4 * (1+1/R.c) := by
  have hc := R.hc
  rcases (h y).1.eq_or_lt with he|he
  · rw [crossCol,← he,zero_mul,zero_mul,abs_zero]
    positivity
  rw [crossCol,abs_mul,abs_mul,abs_of_pos he]
  exact mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) (h y).2).trans (hg y he))
    (d.bias_bound i l v y) (abs_nonneg _) (by positivity)


end DeletionWitness

end Subthree.Run
