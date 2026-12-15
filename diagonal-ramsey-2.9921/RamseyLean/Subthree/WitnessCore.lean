import Subthree.WitnessCorrection

/-! Section 36 on the two-sided central set. The bound holds simultaneously for all unit column multipliers. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}


def coreError (l : Bool) (n : ℕ) := d.charge l n + d.correction l n

lemma core_decay (l : Bool) : Rapid (d.coreError l) :=
  (d.charge_decay l).add (d.correction_decay l)

theorem core_lower (l : Bool) :
    ∀ᶠ i in U, ∀ g, d.Supported i l g → (∀ y, g y ∈ Set.Icc (0:ℝ) 1) →
      -d.coreError l (R.pwr i) ≤ Bulk.score (d.σ i) (R.columnWeights l i)
        ((R.x i).entries l) (d.mass i) g (d.gain i l) := by
  filter_upwards [d.ready,d.centered_lower l] with i hi hc g hg h
  unfold coreError
  linarith only [hc g hg h,d.change_score hi hg h]


end DeletionWitness

end Subthree.Run
