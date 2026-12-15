import Subthree.CommonSubsequence

/-! Frobenius norm comparison under positive semidefinite domination. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable {A : Matrix I K ℝ} {B : Matrix J K ℝ}

lemma gram_dominates (h : (Aᵀ*A-Bᵀ*B).PosSemidef) (X : Matrix K L ℝ) :
    ‖B*X‖ ≤ ‖A*X‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  have he := positive_energy h X
  rwa [Matrix.sub_mul,inner_sub_right,Matrix.mul_assoc,Matrix.mul_assoc Bᵀ,
    ← move_left,← move_left,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,
    sub_nonneg] at he

lemma gram_dominates_eq (h : (Aᵀ*A-Bᵀ*B).PosSemidef) {X Y : Matrix K L ℝ}
    (he : A*X = A*Y) : B*X = B*Y := by
  have hh := gram_dominates h (X-Y)
  rwa [Matrix.mul_sub,Matrix.mul_sub,he,sub_self,norm_zero,norm_le_zero_iff,sub_eq_zero] at hh

lemma scaling_refl [DecidableEq K] (d : K → ℝ) :
    Matrix.diagonal d * Matrix.diagonal (fun k => (d k)⁻¹) * Matrix.diagonal d =
      Matrix.diagonal d := by
  rw [Matrix.diagonal_mul_diagonal,Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  by_cases h : d i = 0 <;> simp [h]

end Subthree.Frob
