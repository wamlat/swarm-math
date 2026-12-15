import Subthree.TruncatedTrace

/-! Diagonalize a positive covariance of determinant one. Its logarithmic cost terms sum to zero. -/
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

lemma determinant_axes (q : Axes I) (d : I → ℝ) :
    (q.mat d).det = ∏ i, d i := by
  have he := congrArg Matrix.det q.ortho.right
  rw [Matrix.det_mul,Matrix.det_one] at he
  rw [Axes.mat,Matrix.det_mul,Matrix.det_mul,Matrix.det_diagonal,
    mul_right_comm,he,one_mul]

lemma shape_fee (S : Shape I) (hd : (1 + S.mat).det = 1) :
    S.feeSum = S.mat.trace / 2 := by
  have he : ∏ i, (1 + S.d i) = 1 := by
    rw [← determinant_axes S.basis,Axes.add,S.basis.one]
    exact hd
  have hl : ∑ i, log (S.scale i) = 0 := by
    have hh := congrArg log he
    rw [Real.log_prod (fun i _ => (S.pos i).ne'),Real.log_one] at hh
    simp only [Shape.scale,Real.log_sqrt (S.pos _).le,← Finset.sum_div,hh,zero_div]
  rw [Shape.feeSum]
  simp only [fee,S.scale_sq,add_sub_cancel_left,Finset.sum_sub_distrib,hl,sub_zero,
    ← Finset.sum_div,Shape.mat,S.basis.trace]

end Normal
end Subthree.Ent
