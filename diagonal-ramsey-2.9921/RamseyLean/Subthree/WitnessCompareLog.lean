import Subthree.WitnessComparePair

/-! Uniform comparison of the average edge entropy in each block with its pivot expectation. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def logTest (i : ℕ) (v : R.Row i) := (d.σ i).mean (edgeLog (d.K i) v)

def logError (n : ℕ) := eps n ^ 22 / d.ξ^2

lemma log_decay : Rapid d.logError := by
  unfold logError
  simp only [div_eq_mul_inv]
  exact ((eps_degree 22).rapid (by norm_num)).right _

theorem compare_log (hi : d.Ready i) {law : Weights (Path R i)}
    (hl : d.Ensemble i law) (r : Round R i) :
    |law.mean (fun v => Sampling.block (slots R i) r v (d.logTest i)) -
      (d.ρ i).mean (d.logTest i)| ≤ d.logError (R.pwr i) :=
  single_block hl.process (fun _ h => d.entropy hi (d.nearby h)) (slots R i) r


end DeletionWitness

end Subthree.Run
