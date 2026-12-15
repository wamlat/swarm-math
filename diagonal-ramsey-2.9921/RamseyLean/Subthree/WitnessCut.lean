import Subthree.SamplingExclude

/-! Apply the cut estimate to an arbitrary number of block increments. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def multCost (l : Bool) (j n : ℕ) := (d.blockLimit+1)^j * d.price l n

def Controls (i : ℕ) (l : Bool) (j : ℕ) (X : R.Row i → R.Col i → ℝ) :=
  Sampling.Cut (d.σ i) (R.columnWeights l i) ((R.x i).entries l) X
    (d.multCost l j (R.pwr i))

lemma multCost_pos (hi : d.Ready i) (l : Bool) (j : ℕ) : 0 < d.multCost l j (R.pwr i) :=
  mul_pos (pow_pos (add_pos d.blockLimit_pos zero_lt_one) _) (d.control hi l).2.pos

lemma controls_one (hi : d.Ready i) (l : Bool) :
    d.Controls i l 0 (fun _ _ => 1) := by
  unfold Controls multCost
  rw [pow_zero,one_mul]
  exact cut_one (d.control hi l).2

lemma controls_more (l : Bool) {j : ℕ} {X : R.Row i → R.Col i → ℝ} (h : d.Controls i l j X)
    (r : Round R i) (v : Path R i) :
    d.Controls i l (j+1) (fun u y => d.blockInc i l r v u y * X u y) := by
  have he : d.multCost l (j+1) (R.pwr i) = (d.blockLimit+1) * d.multCost l j (R.pwr i) := by
    rw [multCost,multCost,pow_succ',mul_assoc]
  unfold Controls at *
  rw [he]
  intro p f g a c hp ha hc hf hg
  exact Cut.block (w := d.w i) (H := d.H i l) h (inv_pos.mpr d.pos).le (one_div_pos.mpr R.hc).le
    (fun v u => (abs_of_nonneg (d.w_range i v u).1).trans_le (d.w_range i v u).2)
    (fun v y => (abs_of_nonneg (d.H_range i l v y).1).trans_le (d.H_range i l v y).2)
    (slots R i) r v hp ha hc hf hg


end DeletionWitness

end Subthree.Run
