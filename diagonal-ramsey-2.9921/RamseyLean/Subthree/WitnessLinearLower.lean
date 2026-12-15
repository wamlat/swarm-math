import Subthree.WitnessExcludedRows

/-! The linear contribution of one block after imposing the good-row restriction. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def linearError (l : Bool) (n : ℕ) := d.error l n + d.rowError l 1 n

lemma linear_decay (l : Bool) : Rapid (d.linearError l) :=
  (d.error_decay l).add (d.rowError_decay l 1)

theorem linear_lower (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ g, Pattern.UnitTest g →
    ∀ r : Round R i, d.evaluate i l (d.mass i) g (d.gain i l) - d.linearError l (R.pwr i) ≤
      law.mean (fun v => d.evaluate i l (d.goodMass i v) g (d.blockInc i l r v)) := by
  filter_upwards [d.ready,d.exclude_rows l,d.compare_one l] with i hi he hc law hl g hg r
  have ha := he law hl g hg 1 _ (d.controls_linear hi l r)
  have hb := hc law hl (d.mass i) g (fun u =>
    (abs_of_nonneg (d.mass_range i u).1).trans_le (d.mass_range i u).2)
    (fun y => (abs_of_nonneg (hg y).1).trans_le (hg y).2) r
  unfold linearError
  linarith only [ha,(abs_le.mp hb).1]


end DeletionWitness

end Subthree.Run
