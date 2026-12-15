import Subthree.MarginalCap

/-! The independent shifts cost at most four times their common trace budget before scaling. -/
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

omit [DecidableEq J] in
lemma MarginalCap.correction_cost (hw : MarginalCap μ ν w) (u : W → Vec J) (v : V → Vec J)
    (hu : μ.mean (fun i => ‖u i‖^2) ≤ c) (hv : ν.mean (fun j => ‖v j‖^2) ≤ c) :
    μ.mean (fun i => ν.mean (fun j => w i j * (‖u i+v j‖^2/2))) ≤ 4*c := by
  have he (i : W) (j : V) :
      w i j * (‖u i+v j‖^2/2) ≤ w i j * ‖u i‖^2 + w i j * ‖v j‖^2 := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw.nonneg i j)
    linarith only [norm_pair (u i) (v j)]
  apply (μ.mean_mono fun i => ν.mean_mono (he i)).trans
  simp only [Weights.mean_add]
  have ha := hw.row_cost (fun i => sq_nonneg ‖u i‖)
  have hb := hw.col_cost (fun j => sq_nonneg ‖v j‖)
  linarith only [ha,hb,hu,hv]

end Normal
end Subthree.Ent
