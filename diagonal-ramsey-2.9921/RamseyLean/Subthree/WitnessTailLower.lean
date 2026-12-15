import Subthree.WitnessRestore

/-! Section 38. Signed lower bound for all remaining degrees, uniform in both the sampling law and the mask. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def tailError (l : Bool) (n : ℕ) := d.tollError l n + d.patternError l n + d.jointError l n

lemma tail_decay (l : Bool) : Rapid (d.tailError l) :=
  ((d.tollError_decay l).add (d.pattern_decay l)).add (d.joint_tiny l).rapid

theorem tail_lower (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ g, Pattern.UnitTest g →
      -(rounds (R.pwr i) * d.debt i l g) - d.tailError l (R.pwr i) ≤
        law.mean (fun v => d.evaluate i l (d.goodMass i v) g (d.tail i l v)) := by
  filter_upwards [d.clipped_lower l,d.toll_mean l,d.bitLoss_mean l,d.restore l]
    with i hc ht hb hr law hl g hg
  have hx := law.mean_mono (hc g hg)
  rw [Weights.mean_sub,Weights.mean_sub,Weights.mean_const] at hx
  unfold tailError
  linarith only [hx,ht law hl g hg,hb law hl,hr law hl g hg]


end DeletionWitness

end Subthree.Run
