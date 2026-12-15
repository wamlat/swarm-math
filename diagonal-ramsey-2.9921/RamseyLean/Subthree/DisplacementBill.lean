import Subthree.CorrectedGaussian

/-! Use the marginal constraints to leave only the weighted displacement term in the Gaussian charge. -/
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

lemma displacement_bill (hw : MarginalCap μ ν w) (hs : 0 ≤ s)
    (x : W → Vec I) (S : V → Shape I) (hf : ∀ j, 0 ≤ (S j).feeSum) :
    μ.mean (fun i => ν.mean (jointBill w s x S i)) ≤
      μ.mean (fun i => ν.mean fun j => xlog (w i j)) +
      2 * ν.mean (fun j => (S j).feeSum) +
      4*s*μ.mean (fun i => ‖x i‖^2) +
      2*s*μ.mean (fun i => ν.mean fun j => w i j * ‖(S j).mat*x i‖^2) := by
  have he (i : W) (j : V) : jointBill w s x S i j ≤
      xlog (w i j) + w i j*(S j).feeSum + 2*s*(w i j*‖x i‖^2) +
        2*s*(w i j*‖(S j).mat*x i‖^2) := by
    unfold jointBill
    have hu := mul_le_mul_of_nonneg_left (norm_pair (x i) ((S j).mat*x i))
      (mul_nonneg hs (hw.nonneg i j))
    linarith only [hu]
  apply (μ.mean_mono fun i => ν.mean_mono (he i)).trans
  simp only [Weights.mean_add,Weights.mean_scale]
  have hu := mul_le_mul_of_nonneg_left (hw.row_cost (fun i => sq_nonneg ‖x i‖)) hs
  linarith only [hw.col_cost hf,hu]

end Normal
end Subthree.Ent
