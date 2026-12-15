import Subthree.WitnessBlockMean

/-! Single-block replacement on the graph for all product tests. Identify the square with the Section 36 score. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def evaluate (i : ℕ) (l : Bool) (f : R.Row i → ℝ) (g : R.Col i → ℝ) :=
  Sampling.value (d.σ i) (R.columnWeights l i) (Sampling.weight ((R.x i).entries l) f g)

lemma square (i : ℕ) (l : Bool) (f : R.Row i → ℝ) (g : R.Col i → ℝ) :
    d.evaluate i l f g (fun u y => d.gain i l u y ^ 2) =
      Bulk.score (d.σ i) (R.columnWeights l i) ((R.x i).entries l) f g (d.gain i l) := by
  rw [Bulk.score_avg]
  refine Ent.eq_mean _ fun _ _ => Ent.eq_mean _ fun _ _ => ?_
  unfold Sampling.weight
  ring

theorem compare_one (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law →
      ∀ (f : R.Row i → ℝ) (g : R.Col i → ℝ), (∀ u, |f u| ≤ 1) → (∀ y, |g y| ≤ 1) →
      ∀ r : Round R i, |law.mean (fun v => d.evaluate i l f g (d.blockInc i l r v)) -
        d.evaluate i l f g (d.gain i l)| ≤ d.error l (R.pwr i) := by
  filter_upwards [d.ready,d.tests l] with i hi ht law hl f g hf hg r
  have h := Sampling.compare_one hl.process (ht f g hf hg) (slots R i) r
  have he := d.expected hi l (Sampling.weight ((R.x i).entries l) f g) (fun x => x)
  rw [he] at h
  exact h


end DeletionWitness

end Subthree.Run
