import Subthree.RetentionProjectionCell

/-! The disjoint sum of the cell projections is a single orthogonal projection on all rows. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open scoped Classical
namespace Split
variable [DecidableEq W] (D : Split μ A) {a c : A}
variable [DecidableEq I] {x : A → W → Vec I}
  (s : ∀ a, Spectrum (analysis (D.part a) (x a)) 1)

lemma select_piece (h : a ≠ c) : D.selector a * D.piece s c = 0 := by
  rw [← D.piece_cut s c,← Matrix.mul_assoc,D.select_orth h,Matrix.zero_mul]

lemma piece_orthogonal (h : a ≠ c) : D.piece s a * D.piece s c = 0 := by
  rw [← D.cut_piece s a,Matrix.mul_assoc,D.select_piece s h,Matrix.mul_zero]

def projection := ∑ a, D.piece s a

lemma projection_isProj : IsProj (D.projection s) := by
  constructor
  · simp only [projection,Matrix.transpose_sum,fun a => (D.piece_proj s a).symm]
  rw [projection,Matrix.sum_mul]
  apply sum_congr rfl
  intro j hj
  rw [Matrix.mul_sum,sum_eq_single_of_mem j hj]
  · exact (D.piece_proj s j).square
  exact fun _ _ hi => D.piece_orthogonal s hi.symm

lemma select_projection (a : A) :
    D.selector a * D.projection s = D.piece s a := by
  rw [projection,Matrix.mul_sum,sum_eq_single_of_mem a (mem_univ a)]
  · exact D.piece_cut s a
  exact fun _ _ hi => D.select_piece s hi.symm

lemma projection_select (a : A) :
    D.projection s * D.selector a = D.piece s a := by
  simpa only [Matrix.transpose_mul,(D.piece_proj s a).symm,(D.select_proj a).symm,
    (D.projection_isProj s).symm] using congrArg Matrix.transpose (D.select_projection s a)


end Split

end Subthree.Frob.Residual.Retain
