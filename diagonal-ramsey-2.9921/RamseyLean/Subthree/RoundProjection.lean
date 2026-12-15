import Subthree.CommonFactor

/-! Rounding a symmetric matrix to an orthogonal projection.
Annihilation is preserved, and distance to any given projection
increases by at most a factor of two. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq J]

def roundBit (t : ℝ) := if 1/2 < t then (1:ℝ) else 0

lemma round_sq (t : ℝ) : roundBit t * roundBit t = roundBit t := by
  unfold roundBit
  split <;> simp

lemma round_error (x y : ℝ) (hy : y*y = y) :
    (roundBit x - y)^2 ≤ 4*(x-y)^2 := by
  have h : y = 0 ∨ y = 1 := by
    rcases mul_eq_zero.mp (show y*(y-1) = 0 by linarith) with h|h
    · exact Or.inl h
    exact Or.inr (sub_eq_zero.mp h)
  rcases h with rfl|rfl <;> unfold roundBit <;> split <;> nlinarith [sq_nonneg (x-1)]

namespace Axes
variable (q r : Axes J)

lemma bit_proj (d : J → ℝ) : IsProj (q.mat (fun j => roundBit (d j))) := by
  refine ⟨q.symm _,?_⟩
  rw [← q.mul]
  exact congrArg q.mat (funext fun j => round_sq (d j))

lemma bit_defect (d e : J → ℝ) (he : ∀ i, e i * e i = e i) :
    ‖q.mat (fun j => roundBit (d j))-r.mat e‖ ≤ 2*‖q.mat d-r.mat e‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,← q.ortho.transpose.norm_left (q.mat (fun j => roundBit (d j))-r.mat e),
    ← q.ortho.transpose.norm_left (q.mat d-r.mat e),
    ← r.ortho.norm_right (q.Qᵀ * (q.mat (fun j => roundBit (d j))-r.mat e)),
    ← r.ortho.norm_right (q.Qᵀ * (q.mat d-r.mat e)),norm_square,norm_square,mul_sum]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun j _ => ?_
  rw [change,change,mul_pow,mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  simpa only [show (2:ℝ)^2 = 4 by norm_num] using round_error (d i) (e j) (he j)

lemma bit_kernel (d : J → ℝ) {E : Matrix J J ℝ} (h : E*q.mat d = 0) :
    E*q.mat (fun j => roundBit (d j)) = 0 := by
  let e j := roundBit (d j)/d j
  have he : q.mat (fun j => roundBit (d j)) = q.mat d * q.mat e := by
    rw [← q.mul]
    apply congrArg q.mat
    funext j
    by_cases hj : d j = 0
    · norm_num [roundBit,hj]
    exact (mul_div_cancel₀ _ hj).symm
  rw [he,← Matrix.mul_assoc,h,Matrix.zero_mul]

end Axes
end Subthree.Frob
