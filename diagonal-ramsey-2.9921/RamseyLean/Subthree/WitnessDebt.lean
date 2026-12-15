import Subthree.PatternPay

/-! The main contribution to the signed error is the product of the two negative parts against the chosen column mask. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def minusD (i : ℕ) (l : Bool) := Pattern.negative (d.σ i) ((R.x i).entries l)

def debt (i : ℕ) (l : Bool) (g : R.Col i → ℝ) :=
  (R.columnWeights l i).mean fun y => g y * (d.minusB i l y * d.minusD i l y)

def toll (i : ℕ) (l : Bool) (g : R.Col i → ℝ) (v : Path R i) :=
  (R.columnWeights l i).mean fun y => g y * (d.tailBound i l v y * d.minusD i l y)

def tollError (l : Bool) (n : ℕ) :=
  (d.cubic n + d.linearCost n)*d.price l n + coarseCost n*(d.price l n * √(eps n^30))

lemma pay_for_one (i : ℕ) (l : Bool) (g : R.Col i → ℝ) (hg : Pattern.UnitTest g)
    (v : Path R i) :
    d.toll i l g v ≤ (d.cubic (R.pwr i) + d.linearCost (R.pwr i)) *
        (R.columnWeights l i).mean (d.minusD i l) +
      coarseCost (R.pwr i) * (R.columnWeights l i).mean
        (fun y => hit (¬ d.GoodColumn i l v y) * d.minusD i l y) +
      rounds (R.pwr i) * d.debt i l g := by
  unfold toll debt
  rw [← Weights.mean_scale,← Weights.mean_scale,← Weights.mean_scale,
    ← Weights.mean_add,← Weights.mean_add]
  apply (R.columnWeights l i).mean_mono
  intro y
  have ht := Pattern.paying (hg y) (show 0 ≤ d.minusD i l y from le_max_right _ _)
    (d.cubic_nn (R.pwr i)) (d.linearCost_nn (R.pwr i)) (coarseCost_nn (R.pwr i))
    (hit_mem (¬ d.central i l y)) (hit_mem (¬ d.GoodColumn i l v y)).1
    (rounds (R.pwr i) * d.minusB i l y)
  exact ht.trans_eq (by ring)


end DeletionWitness

end Subthree.Run
