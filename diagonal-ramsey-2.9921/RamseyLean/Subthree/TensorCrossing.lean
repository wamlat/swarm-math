import Subthree.TensorTest

/-! When one split cuts a block of another, the scalar product
is bounded by a single operator norm and three Hilbert norms. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
namespace Tensor

variable {M : Type} [Fintype M]

lemma four_sum (A : Matrix I J ℝ) (B : Matrix K L ℝ)
    (C : Matrix I K ℝ) (D : Matrix J L ℝ) :
    (∑ i, ∑ j, ∑ k, ∑ l, (A i j * B k l) * (C i k * D j l)) =
    ⟪A * (D * Bᵀ), C⟫ := by
  rw [inner_entries]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_apply,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_apply,mul_sum,sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [Matrix.transpose_apply]
  ring

lemma crossed (e : (I × J) × (K × L) ≃ M) (x y : Vec M)
    (A : Matrix I J ℝ) (B : Matrix K L ℝ) (C : Matrix I K ℝ) (D : Matrix J L ℝ)
    (hx : ∀ i j k l, x (e ((i,j),(k,l))) () = A i j * B k l)
    (hy : ∀ i j k l, y (e ((i,j),(k,l))) () = C i k * D j l)
    {c : ℝ} (hc : 0 ≤ c) (ha : Op A c) :
    |⟪x,y⟫| ≤ c * (‖B‖ * ‖C‖ * ‖D‖) := by
  rw [entries,← e.sum_comp]
  simp only [Fintype.sum_prod_type,hx,hy]
  rw [four_sum,← Real.norm_eq_abs]
  apply (norm_inner_le_norm _ _).trans
  have hd := op_of_frob D Bᵀ
  rw [Matrix.frobenius_norm_transpose] at hd
  exact (mul_le_mul_of_nonneg_right
    ((ha _).trans (mul_le_mul_of_nonneg_left hd hc)) (norm_nonneg _)).trans_eq (by ring)

end Tensor
end Subthree.Frob
