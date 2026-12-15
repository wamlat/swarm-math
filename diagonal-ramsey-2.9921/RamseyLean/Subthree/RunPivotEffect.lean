import Subthree.RunPivotTuple

/-! The product action approximates the sum of scores under any tuple law of bounded density. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}

variable (k : ℕ)

theorem Factor.effect_square {a : R.Factor j} (h : a.Matches S) :
    Tendsto (fun i => (R.sample k i).mean fun v =>
      Weighted.energy (R.rowWeights i) fun w => a.effect i v w - R.totalScore S i v w) U (𝓝 0) := by
  have ht := ((a.linear_square k).const_mul 2).add
    ((((Factor.response_square h).const_mul (k:ℝ)).const_mul (k:ℝ)).const_mul 2)
  simp only [mul_zero,add_zero] at ht
  apply squeeze_zero (fun i => (R.sample k i).mean_nonneg (fun _ => Weighted.energy_nn _ _)) _ ht
  intro i
  exact draws_error (k := k) (R.rowWeights i) (R.rowWeights i)
    (a.response i) (S i) (a.effect i)

theorem Factor.effect_dominated {a : R.Factor j} (h : a.Matches S)
    {σ : ∀ i, Weights (R.Tuple k i)} {D : ℝ}
    (hd : ∀ᶠ i in U, Ent.Density (σ i) (R.sample k i) D) :
    Tendsto (fun i => (σ i).mean fun v =>
      Weighted.energy (R.rowWeights i) fun w => a.effect i v w - R.totalScore S i v w) U (𝓝 0) :=
  change_mean_zero hd (fun _ _ => Weighted.energy_nn _ _) (Factor.effect_square k h)

end Subthree.Run
