import Subthree.FlatUniform

/-! The diagonal of the second moment of a contraction records energy retained in each coordinate. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Axes
variable [DecidableEq I] (q : Axes I) (A : Matrix J I ℝ)

def retained (i : I) := ((A*q.Q)ᵀ*(A*q.Q)) i i

lemma retained_nn (i : I) : 0 ≤ q.retained A i := by
  simp only [retained,Matrix.mul_apply,Matrix.transpose_apply,← sq]
  positivity

lemma retained_one (h : Op A 1) (i : I) : q.retained A i ≤ 1 := by
  have hh : Op (A*q.Q) 1 := Op.compose_one h q.ortho.isometry
  exact (le_abs_self _).trans
    (Op.entry (Op.compose_one (Op.transpose hh zero_le_one) hh) i i)

lemma retained_total : ∑ i, q.retained A i = ‖A‖^2 := by
  change ((A*q.Q)ᵀ*(A*q.Q)).trace = _
  rw [← inner_trace,real_inner_self_eq_norm_sq,q.ortho.norm_right]

lemma retained_energy (d : I → ℝ) :
    ‖A*q.mat d‖^2 = ∑ i, q.retained A i * (d i)^2 := by
  rw [mat,← Matrix.mul_assoc,← Matrix.mul_assoc,q.ortho.transpose.norm_right,
    norm_square,sum_comm]
  apply sum_congr rfl
  intro i _
  simp only [retained,Matrix.mul_diagonal,Matrix.mul_apply (M := (A*q.Q)ᵀ),
    Matrix.transpose_apply,mul_pow,sum_mul,← sq]

end Axes

end Subthree.Frob
