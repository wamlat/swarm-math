import Subthree.WitnessColumnTest

/-! Test the joint mass against any column observable with bounded mean square. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


lemma standard_sq (i : ℕ) (l : Bool) (law : Weights (Path R i)) (z : R.Col i → ℝ) :
    d.triple i l law (fun v u y => (d.standardTest i l z v u y)^2) ≤
      (R.columnWeights l i).mean (fun y => (z y)^2) := by
  apply law.mean_le
  intro v
  apply (d.σ i).mean_le
  intro u
  apply (R.columnWeights l i).mean_mono
  intro y
  have hm := d.mass_range i u
  have hn := d.mask_mem i l y
  dsimp only [standardTest]
  rw [sq_le_sq,abs_mul,abs_of_nonneg (mul_nonneg hm.1 hn.1)]
  exact mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_right hm.1 hn.2).trans hm.2)

lemma column_test (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ (z : R.Col i → ℝ) (b : ℝ), 0 ≤ b →
      (R.columnWeights l i).mean (fun y => (z y)^2) ≤ b^2 →
      |(experiment law).mean (d.columnTest i l z) -
        d.barM i * (R.columnWeights l i).mean (fun y => d.mask i l y*z y)| ≤
          d.jointLoss l (R.pwr i)*b := by
  filter_upwards [d.test_product l] with i h law hl z b hb hz
  rw [d.column_identity,← d.standard_mean i l law]
  exact h law hl _ _ _ hb ((d.standard_sq i l law z).trans hz)


end DeletionWitness

end Subthree.Run
