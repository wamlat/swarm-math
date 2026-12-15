import Subthree.WitnessConstant

/-! Exact expansion of the conditional product score on the good rows, averaged over any path law. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix Residual Tensor Features Rates
variable {s : Setting} {P : Plan s} {R : Run P}

namespace DeletionWitness
variable (d : R.DeletionWitness) {i : ℕ} {l : Bool}

open Sampling


def whole (i : ℕ) (l : Bool) (v : Path R i) (u : R.Row i) (y : R.Col i) :=
  Expansion.full univ (d.increments i l v u y)

def pathTest (i : ℕ) (l : Bool) (law : Weights (Path R i)) (g : R.Col i → ℝ)
    (X : Path R i → R.Row i → R.Col i → ℝ) :=
  law.mean (fun v => d.evaluate i l (d.goodMass i v) g (X v))

lemma expand (i : ℕ) (l : Bool) (law : Weights (Path R i)) (g : R.Col i → ℝ) :
    d.pathTest i l law g (d.whole i l) =
      d.pathTest i l law g (fun _ _ _ => 1) +
      (∑ r, d.pathTest i l law g (d.blockInc i l r)) +
      (∑ r, ∑ t ∈ univ.erase r,
        d.pathTest i l law (d.centralMask i l g) (d.productPair i l r t)) * (1/2) +
      d.pathTest i l law g (d.tail i l) := by
  let F := fun v => Sampling.weight ((R.x i).entries l) (d.goodMass i v) g
  let G := fun v => Sampling.weight ((R.x i).entries l) (d.goodMass i v) (d.centralMask i l g)
  have he (v u y) : G v u y = F v u y * hit (d.central i l y) := by
    unfold G F Sampling.weight centralMask
    ring
  exact integrated_expansion law (d.σ i) (R.columnWeights l i) (d.increments i l)
    (d.central i l) he


end DeletionWitness

end Subthree.Run
