import Subthree.LimitConstraints

/-! Real rectangular matrices with the Frobenius inner product.
The operator bound will be a separate predicate. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def pairing (A B : Matrix I J ℝ) := ∑ i, ∑ j, A i j * B i j

lemma norm_square (A : Matrix I J ℝ) : ‖A‖^2 = ∑ i, ∑ j, (A i j)^2 := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp only [Real.rpow_two,Real.norm_eq_abs,sq_abs]

lemma pairing_self (A : Matrix I J ℝ) : pairing A A = ‖A‖^2 := by
  rw [norm_square]
  simp only [pairing,pow_two]

scoped instance frobeniusInner : InnerProductSpace ℝ (Matrix I J ℝ) where
  inner := pairing
  norm_sq_eq_re_inner A := (pairing_self A).symm
  conj_inner_symm A B := by
    change pairing B A = pairing A B
    simp only [pairing,mul_comm (B _ _) (A _ _)]
  add_left A B D := by
    change pairing (A+B) D = _
    simp only [pairing,Matrix.add_apply,add_mul,sum_add_distrib]
  smul_left A B r := by
    change pairing (r • A) B = r * pairing A B
    simp only [pairing,Matrix.smul_apply,smul_eq_mul,mul_sum,mul_assoc]

lemma inner_entries (A B : Matrix I J ℝ) :
    ⟪A,B⟫ = ∑ i, ∑ j, A i j * B i j := rfl

lemma inner_trace (A B : Matrix I J ℝ) :
    ⟪A,B⟫ = (Aᵀ * B).trace := by
  simp only [inner_entries,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
  exact sum_comm

lemma inner_trace' (A B : Matrix I J ℝ) :
    ⟪A,B⟫ = (A * Bᵀ).trace := by
  simp only [inner_entries,Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]

lemma inner_transpose (A B : Matrix I J ℝ) :
    ⟪Aᵀ,Bᵀ⟫ = ⟪A,B⟫ := by
  rw [inner_trace,Matrix.transpose_transpose,← inner_trace']

lemma move_left (A : Matrix I J ℝ) (B : Matrix J K ℝ) (D : Matrix I K ℝ) :
    ⟪A*B,D⟫ = ⟪B,Aᵀ*D⟫ := by
  rw [inner_trace,inner_trace,Matrix.transpose_mul,Matrix.mul_assoc]

lemma move_right (A : Matrix I J ℝ) (B : Matrix J K ℝ) (D : Matrix I K ℝ) :
    ⟪A*B,D⟫ = ⟪A,D*Bᵀ⟫ := by
  rw [inner_trace',inner_trace',Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.mul_assoc]

lemma cross (A : Matrix I J ℝ) (B : Matrix K J ℝ) :
    ‖A*Bᵀ‖^2 = ⟪Aᵀ*A,Bᵀ*B⟫ := by
  rw [← real_inner_self_eq_norm_sq,move_left,← Matrix.mul_assoc,real_inner_comm,move_right,
    Matrix.transpose_transpose]

lemma cross_bound (A : Matrix I J ℝ) (B : Matrix K J ℝ) :
    ‖A*Bᵀ‖^2 ≤ ‖Aᵀ*A‖*‖Bᵀ*B‖ := by
  rw [cross]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

lemma gram_norm (A : Matrix I J ℝ) : ‖A*Aᵀ‖ = ‖Aᵀ*A‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),cross,real_inner_self_eq_norm_sq]

end Subthree.Frob
