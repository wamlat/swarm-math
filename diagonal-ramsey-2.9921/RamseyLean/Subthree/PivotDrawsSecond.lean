import Subthree.RunPivotScoreBound

/-! The sum of the scores on a tuple has bounded mean square at each fixed length. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Pivot
open Retain
variable {H G : Type} [Fintype H] [Fintype G]
  {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix K W ℝ} {e : I × J ≃ L}

open Observe
variable {m k : ℕ}

lemma draws_second (μ : Weights W) (ν : Weights V) (S : V → W → ℝ) (k : ℕ) :
    (draws k μ).mean (fun v => Weighted.energy ν fun w => ∑ l, S w (v l)) ≤
      2 * (k * (k * μ.mean (fun v => ν.mean fun w => (S w v)^2))) := by
  simpa [Weighted.energy,Weights.mean_const] using draws_error (k := k) μ ν (fun _ _ => 0) S (fun _ _ => 0)

end Pivot

end Residual

end Subthree.Frob
