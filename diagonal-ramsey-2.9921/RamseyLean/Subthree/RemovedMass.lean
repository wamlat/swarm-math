import Subthree.TrimBoth

/-! The mass removed by the two marginal factors is bounded by twice the mean squared positive excess. -/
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

lemma trim_entry {z : ℝ} (hz : 0 ≤ z) (a b : ℝ) :
    z - trim a*trim b*z ≤ (z-trim a*z) + (z-trim b*z) := by
  have he := mul_nonneg (mul_nonneg (sub_nonneg.mpr (trim_le a)) (sub_nonneg.mpr (trim_le b))) hz
  linarith only [he]

lemma removed_mass (μ : Weights W) (ν : Weights V) (hw : ∀ i j, 0 ≤ w i j) :
    μ.mean (fun i => ν.mean fun j => w i j - trimmed μ ν w i j) ≤
      2 * μ.mean (fun i => ν.mean fun j => upperLoss (w i j)) := by
  apply (μ.mean_mono fun i => ν.mean_mono fun j =>
    trim_entry (hw i j) (ν.mean (w i)) (μ.mean (fun l => w l j))).trans
  simp only [Weights.mean_add]
  rw [two_mul]
  apply add_le_add (μ.mean_mono fun i => trim_loss ν (w i))
  rw [Weights.mean_comm,Weights.mean_comm μ ν (fun i j => upperLoss (w i j))]
  exact ν.mean_mono fun j => trim_loss μ (fun i => w i j)

end Normal
end Subthree.Ent
