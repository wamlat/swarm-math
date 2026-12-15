import Subthree.WitnessPatternError

/-! Apply the finite pattern theorem path by path to the graph entries and then bound its average cost. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma bitLoss_mean (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      law.mean (d.bitLoss i l) ≤ d.patternError l (R.pwr i) := by
  filter_upwards [d.bit_positive l,d.tailBound_mean l] with i hp ht law hl
  unfold bitLoss patternError
  rw [Weights.mean_scale,Weights.mean_scale,Weights.mean_add,Weights.mean_const,Weights.mean_scale]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (ht law hl) hp.2) le_rfl) hp.1.le) (by norm_num)

lemma clipped_lower (l : Bool) :
    ∀ᶠ i in U, ∀ g, Pattern.UnitTest g → ∀ v,
      0 - d.toll i l g v - d.bitLoss i l v ≤
        d.evaluate i l (fun _ => 1) g (d.clipped i l v) := by
  filter_upwards [d.ready,R.matrix_input l,R.pwr_limit.eventually d.narrow] with i hi hL hs g hg v
  have hn := Nat.cast_pos.mp (R.pwr_pos i)
  have ht := Pattern.lower hL.tests hi.restricted.1 (d.follows i l v)
    (d.clipped_bound hi hs l v) (d.ceiling_nn _) (fun y => (d.tailBound_mem i l v y).2)
    hg (bitCost_nn hn)
  rw [Pattern.test_value,bitCost_eval hn] at ht
  exact ht


end DeletionWitness

end Subthree.Run
