import Subthree.RealSpectral

/-! Compute a difference of two spectral functions between the
corresponding eigenbases. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq J]

lemma orth_both {Q R : Matrix J J ℝ} (hq : Orth Q) (hr : Orth R)
    (A B : Matrix J J ℝ) : ⟪Qᵀ*A*R,Qᵀ*B*R⟫ = ⟪A,B⟫ := by
  rw [orth_inner hr,move_left,hq.transpose.cancel]

namespace Axes
variable (q r : Axes J)

lemma left (d : J → ℝ) : q.Qᵀ * q.mat d = Matrix.diagonal d * q.Qᵀ := by
  rw [mat,← Matrix.mul_assoc,q.ortho.cancel]

lemma right (d : J → ℝ) : q.mat d * q.Q = q.Q * Matrix.diagonal d := by
  rw [mat,Matrix.mul_assoc,q.ortho.left,Matrix.mul_one]

lemma change (d e : J → ℝ) (i j : J) :
    (q.Qᵀ * (q.mat d - r.mat e) * r.Q) i j =
      (d i - e j) * (q.Qᵀ*r.Q) i j := by
  rw [Matrix.mul_sub,Matrix.sub_mul,left,Matrix.mul_assoc,Matrix.mul_assoc q.Qᵀ,
    right,← Matrix.mul_assoc q.Qᵀ,Matrix.sub_apply,Matrix.diagonal_mul,Matrix.mul_diagonal,
    sub_mul,mul_comm (e j)]

lemma compare (d e u v : J → ℝ) {C : ℝ}
    (h : ∀ i j, (u i - v j)^2 ≤ C * ((d i - e j)*(v j - u i))) :
    ‖q.mat u - r.mat v‖^2 ≤ C * ⟪q.mat d - r.mat e,r.mat v - q.mat u⟫ := by
  rw [← q.ortho.transpose.norm_left (q.mat u - r.mat v),
    ← r.ortho.norm_right (q.Qᵀ * (q.mat u - r.mat v)),norm_square,
    ← orth_both q.ortho r.ortho,← neg_sub (q.mat u) (r.mat v),
    Matrix.mul_neg,Matrix.neg_mul,inner_entries,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [Matrix.neg_apply,change,change,mul_pow]
  exact (mul_le_mul_of_nonneg_right (h i j) (sq_nonneg _)).trans_eq (by ring)

end Axes
end Subthree.Frob
