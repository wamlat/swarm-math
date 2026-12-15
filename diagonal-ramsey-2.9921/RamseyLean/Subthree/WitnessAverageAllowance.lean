import Subthree.PatternRisk

/-! The mean envelope is small enough to buy the full number of pattern bits. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def meanAllowance (n : ℕ) := d.cubic n + d.linearCost n * eps n ^ 45 +
  coarseCost n * (2*eps n ^ 30) + rounds n * eps n ^ 49

lemma missing_means (l : Bool) :
    ∀ᶠ i in U, (R.columnWeights l i).mean (d.minusB i l) ≤ eps (R.pwr i)^49 ∧
      (R.columnWeights l i).mean (fun y => hit (¬ d.central i l y)) ≤ eps (R.pwr i)^45 := by
  filter_upwards [d.base_small l] with i h
  exact ⟨((R.columnWeights l i).mean_mono fun y => max_le (neg_le_abs (d.base i l y))
    (abs_nonneg _)).trans h.1,h.2 _ (fun y => (hit_mem _).2)
    (fun y hy => (hit_zero (not_not.mpr hy)).le)⟩

theorem tailBound_mean (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      law.mean (fun v => (R.columnWeights l i).mean (d.tailBound i l v)) ≤
        d.meanAllowance (R.pwr i) := by
  filter_upwards [d.ready,d.missing_means l,d.good_columns l] with i hi hb hc law hl
  have he := Pattern.transfer (d.control hi l).2 (hc law hl)
  unfold risk at he
  unfold tailBound meanAllowance
  simp only [Weights.mean_add,Weights.mean_const,Weights.mean_scale]
  exact add_le_add (add_le_add (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left hb.2 (d.linearCost_nn _)))
    (mul_le_mul_of_nonneg_left he (coarseCost_nn _)))
    (mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg _))


end DeletionWitness

end Subthree.Run
