import Subthree.RetentionUnitGram

/-! The scalar singular value estimate controls the Gram matrix of the error in the partial isometry. -/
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

lemma singular_error {x : ℝ} (hx : 0 ≤ x) :
    ((1 - multiplier 0 x)^2*x)^2 ≤ (x - sharp 0 x)^2 := by
  rcases hx.eq_or_lt with h|h
  · simp [← h,multiplier,sharp]
  rw [multiplier,sharp,ite_eq_left h,ite_eq_left h]
  have he : (1-1/√x)^2*x = (√x-1)^2 := by
    have hh := Real.sqrt_pos.mpr h
    calc
      _ = ((1-1/√x)*√x)^2 := by rw [mul_pow,Real.sq_sqrt hx]
      _ = _ := by rw [sub_mul,one_mul,div_mul_cancel₀ _ hh.ne']
  have hr : x-1 = (√x+1)*(√x-1) := by rw [← sq_sub_sq,Real.sq_sqrt hx,one_pow]
  rw [he,hr,mul_pow,pow_two ((√x-1)^2)]
  exact mul_le_mul_of_nonneg_right (by nlinarith [Real.sqrt_nonneg x]) (sq_nonneg _)

lemma unit_error :
    ‖(X - unitPart s)ᵀ * (X - unitPart s)‖ ≤ ‖Xᵀ * X - retained s 0‖ := by
  have he : X - unitPart s = X * s.q.mat (fun i => 1 - multiplier 0 (s.e i)) := by
    rw [Axes.sub,Axes.one,Matrix.mul_sub,Matrix.mul_one]
    rfl
  have hm := s.col_sandwich (fun i => 1 - multiplier 0 (s.e i))
  have hs := s.col
  rw [one_smul] at hs hm
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [he,hm,s.q.norm_sq,← hs,retained,← Axes.sub,s.q.norm_sq]
  exact sum_le_sum fun i _ => singular_error (s.en i)

end Subthree.Frob.Residual.Retain
