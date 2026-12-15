import Subthree.ShiftCost

/-! Split every singular value evenly between two factors. Each squared norm is bounded by the trace norm. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem balanced_factors (A : Matrix I J ℝ) :
    ∃ X : Matrix I J ℝ, ∃ Y : Matrix J J ℝ, A = X*Yᵀ ∧
      ‖X‖^2 ≤ nuclear A ∧ ‖Y‖^2 ≤ nuclear A := by
  classical
  obtain ⟨Q,d,hq,hd,hp⟩ := gram_basis A
  obtain ⟨P,ho,he,_⟩ := polar_columns hd hp
  let v := fun j => √(√(d j))
  let D := Matrix.diagonal v
  have hn : ‖D‖^2 = nuclear A := by
    rw [nuclear_sum hq hd hp,diag_norm]
    exact sum_congr rfl fun _ _ => Real.sq_sqrt (Real.sqrt_nonneg _)
  have hs : D*Dᵀ = Matrix.diagonal (fun j => √(d j)) := by
    rw [show D = Matrix.diagonal v from rfl,Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext fun i => Real.mul_self_sqrt (Real.sqrt_nonneg _))
  refine ⟨P*D,Q*D,?_,?_,?_⟩
  · rw [Matrix.transpose_mul,← Matrix.mul_assoc _ Dᵀ,Matrix.mul_assoc P D,hs,
      he,Matrix.mul_assoc,hq.right,Matrix.mul_one]
  · rw [← hn]
    exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [one_mul] using ho D) _
  rw [hq.norm_left,hn]

end Subthree.Frob
