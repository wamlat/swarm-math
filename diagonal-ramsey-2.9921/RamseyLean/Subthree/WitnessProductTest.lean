import Subthree.SamplingTriple

/-! Remove any partial joint product against a test of bounded second moment, including a pivot-dependent logarithm. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


abbrev Tests (R : Run P) (i : ℕ) := Path R i → R.Row i → R.Col i → ℝ

def partialWeight (i : ℕ) (l : Bool) (S : Finset (Round R i)) (v : Path R i)
    (u : R.Row i) (y : R.Col i) := hit (d.Good i v u) * d.productOn i l v u y S

def triple (i : ℕ) (l : Bool) (law : Weights (Path R i)) :=
  Sampling.integral law (d.σ i) (R.columnWeights l i)

def jointLoss (l : Bool) (n : ℕ) := √(d.waveLoss l n)

lemma jointLoss_decay (l : Bool) : Rapid (d.jointLoss l) := (d.wave_decay l).sqrt

theorem test_product (l : Bool) :
    ∀ᶠ i in U, ∀ law, d.Ensemble i law → ∀ S (f : Tests R i) (b : ℝ), 0 ≤ b →
      d.triple i l law (fun v u y => (f v u y)^2) ≤ b^2 →
      |d.triple i l law (fun v u y => d.partialWeight i l S v u y * f v u y) -
        d.triple i l law f| ≤ d.jointLoss l (R.pwr i)*b := by
  filter_upwards [d.mean_square l] with i h law hl S f b hb hf
  exact compare_three law (d.σ i) (R.columnWeights l i) (x := d.partialWeight i l S)
    (y := f) hb (h law hl S) hf


end DeletionWitness

end Subthree.Run
