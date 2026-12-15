import Subthree.ShapeDeterminant

/-! Represent every positive determinant-one covariance by the orthogonal Gaussian construction. -/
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

theorem unit_shape (hp : (1+Q).PosSemidef) (hd : (1+Q).det = 1) :
    ∃ S : Shape I, S.mat = Q ∧ S.feeSum = Q.trace/2 := by
  have hs := positive_symm hp
  rw [Matrix.transpose_add,Matrix.transpose_one,add_right_inj] at hs
  obtain ⟨q,d,rfl⟩ := axes Q hs
  have he : q.mat (fun i => 1 + d i) = 1 + q.mat d := by rw [q.add,q.one]
  have hu : ∀ i, 0 < 1 + d i := by
    have ho := hp.conjTranspose_mul_mul_same q.Q
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,← he,q.diag] at ho
    have ht : (Matrix.diagonal (fun i => 1 + d i)).det = 1 := by
      rw [Matrix.det_diagonal,← determinant_axes q,he,hd]
    have hg := ho.posDef_iff_det_ne_zero.mpr (by rw [ht]; exact one_ne_zero)
    intro i
    simpa using hg.diag_pos (i := i)
  let S : Shape I := ⟨q,d,hu⟩
  exact ⟨S,rfl,shape_fee S hd⟩

end Normal
end Subthree.Ent
