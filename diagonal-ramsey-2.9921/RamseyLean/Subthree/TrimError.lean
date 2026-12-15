import Subthree.TaylorCharge

/-! Averaging the pointwise estimate bounds the error after both marginal cuts. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {J K : Type} [Fintype J] [Fintype K] [DecidableEq J] [DecidableEq K]

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b s : ℝ}
  {h : W → ℝ} {k : V → ℝ}

variable {w : W → V → ℝ} {a c d : ℝ}

lemma trim_error (μ : Weights W) (ν : Weights V) (hw : ∀ i j, 0 ≤ w i j) (X : W → V → ℝ) :
    μ.mean (fun i => ν.mean fun j => |trimmed μ ν w i j - 1 - X i j|) ≤
      μ.mean (fun i => ν.mean fun j => |w i j - 1 - X i j| + 2 * upperLoss (w i j)) := by
  have he (i : W) (j : V) : |trimmed μ ν w i j - 1 - X i j| ≤
      |w i j - 1 - X i j| + (w i j - trimmed μ ν w i j) := by
    have hh : trimmed μ ν w i j - 1 - X i j =
        (w i j - 1 - X i j) - (w i j - trimmed μ ν w i j) := by ring
    rw [hh]
    apply (abs_sub _ _).trans
    rw [abs_of_nonneg (sub_nonneg.mpr (trimmed_le μ ν hw i j))]
  apply (μ.mean_mono fun i => ν.mean_mono (he i)).trans
  simp only [Weights.mean_add,Weights.mean_scale]
  exact add_le_add le_rfl (removed_mass μ ν hw)

end Normal
end Subthree.Ent
