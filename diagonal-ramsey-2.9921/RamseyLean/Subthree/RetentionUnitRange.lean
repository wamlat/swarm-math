import Subthree.RetentionUnitFactor

/-! The range projection fixes exactly the image of the matrix and factors through the matrix itself. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Localize (whitening retained multiplier)
variable [DecidableEq I] [DecidableEq J] {F : Matrix J J ℝ} (s : Spectrum X 1)

lemma zero_sharp {t : ℝ} (h : 0 ≤ t) : sharp 0 t * t = t := by
  rcases h.eq_or_lt with h|h
  · rw [← h,mul_zero]
  rw [sharp,ite_eq_left h,one_mul]

lemma range_gram : s.E 0 * (X * Xᵀ) = X * Xᵀ := by
  have hs := s.row
  rw [one_smul] at hs
  rw [← hs,Spectrum.E,← Axes.mul]
  simp only [zero_sharp (s.dn _)]

lemma range_fixes : s.E 0 * X = X := by
  have hp : (s.E 0 * X-X) * Xᵀ = 0 := by
    rw [Matrix.sub_mul,Matrix.mul_assoc,range_gram,sub_self]
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply sq_zero
  rw [← gram_columns,Matrix.trace_mul_comm,Matrix.transpose_sub,Matrix.transpose_mul,
    Matrix.mul_sub,← Matrix.mul_assoc,hp,Matrix.zero_mul,sub_self,Matrix.trace_zero]

lemma keeps_range {K : Type} [Fintype K] {D : Matrix K I ℝ} (hd : D*X = 0) :
    D * s.E 0 = 0 := by
  rw [← unit_left,← Matrix.mul_assoc,unitPart,← Matrix.mul_assoc,hd,Matrix.zero_mul,
    Matrix.zero_mul]

end Subthree.Frob.Residual.Retain
