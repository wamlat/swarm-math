import Subthree.CommonCommutator

/-! Frobenius estimate for a positive operator and its square root,
obtained in one orthonormal eigenbasis. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq J]

lemma root_scalar {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |√x * (√x-√y)| ≤ |x-y| := by
  have he : x-y = (√x+√y)*(√x-√y) := by
    rw [← sq_sub_sq,Real.sq_sqrt hx,Real.sq_sqrt hy]
  rw [he,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.sqrt_nonneg _)) (abs_nonneg _)

namespace Axes
variable (q : Axes J) (d : J → ℝ)

def root := q.mat (fun i => √(d i))

lemma root_symm : (q.root d)ᵀ = q.root d := q.symm _

lemma root_mul (hd : ∀ i, 0 ≤ d i) : q.root d * q.root d = q.mat d := by
  rw [root,← q.mul]
  congr 1
  exact funext fun i => Real.mul_self_sqrt (hd i)

lemma root_change (hd : ∀ i, 0 ≤ d i) (E : Matrix J J ℝ) (i j : J) :
    (q.Qᵀ * (q.mat d * E - q.root d * E * q.root d) * q.Q) i j =
      (√(d i)*(√(d i)-√(d j))) * (q.Qᵀ*E*q.Q) i j := by
  rw [← q.root_mul d hd,Matrix.mul_assoc (q.root d) (q.root d),
    Matrix.mul_assoc (q.root d) E,← Matrix.mul_sub,
    ← Matrix.mul_assoc q.Qᵀ,root,q.left,Matrix.mul_assoc (Matrix.diagonal _),
    Matrix.mul_assoc (Matrix.diagonal _),Matrix.diagonal_mul,q.multiply,_root_.mul_assoc (√(d i))]

theorem root_estimate (hd : ∀ i, 0 ≤ d i) (E : Matrix J J ℝ) :
    ‖q.mat d * E - q.root d * E * q.root d‖ ≤ ‖q.mat d * E - E * q.mat d‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  conv_lhs =>
    rw [← q.ortho.transpose.norm_left,← q.ortho.norm_right,norm_square]
  conv_rhs =>
    rw [← q.ortho.transpose.norm_left,← q.ortho.norm_right,norm_square]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [q.root_change d hd,q.multiply,mul_pow,mul_pow (d i - d j)]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (root_scalar (hd i) (hd j))) (sq_nonneg _)

end Axes
end Subthree.Frob
