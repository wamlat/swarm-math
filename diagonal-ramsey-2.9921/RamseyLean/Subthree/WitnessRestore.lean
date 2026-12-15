import Subthree.WitnessRestorePoint

/-! Average the entrywise comparison over the same dependent sampling law. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


theorem restore (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ g, Pattern.UnitTest g →
      law.mean (fun v => d.evaluate i l (fun _ => 1) g (d.clipped i l v)) -
        law.mean (fun v => d.evaluate i l (d.goodMass i v) g (d.tail i l v)) ≤
        d.jointError l (R.pwr i) := by
  filter_upwards [R.matrix_input l,d.safe_blocks l] with i hL he law hl g hg
  apply le_trans _ (mul_le_mul_of_nonneg_left (he law hl) (d.jointCost_nn (R.pwr i)))
  unfold jointRisk evaluate Sampling.value
  rw [← Weights.mean_sub,← Weights.mean_scale]
  apply law.mean_mono
  intro v
  rw [← Weights.mean_sub,← Weights.mean_scale]
  apply (d.σ i).mean_except
  intro u hu
  rw [← Weights.mean_sub,← Weights.mean_scale]
  exact (R.columnWeights l i).mean_mono fun y =>
    d.restore_point i l v u y hu g hg (hL.size u y)


end DeletionWitness

end Subthree.Run
