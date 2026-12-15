import Subthree.ProjectionInput

/-! Apply the Frobenius operator estimate to a vector or a single
column. The matrix convention uses columns as coefficients. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Signs
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {X : Matrix W I ℝ}
  {s a b c d u η : ℝ}

lemma Op.vector_sq (h : Op X c) (v : I → ℝ) :
    ∑ i, (∑ l, X i l * v l)^2 ≤ c^2 * ∑ l, v l ^ 2 := by
  let S : Matrix I Unit ℝ := Matrix.of (fun l _ => v l)
  have he := pow_le_pow_left₀ (norm_nonneg _) (h S) 2
  rw [norm_square,mul_pow,norm_square] at he
  simpa [Matrix.mul_apply,S] using he

lemma Op.column_sq (h : Op X c) (l : I) : ∑ i, X i l ^ 2 ≤ c^2 := by
  classical
  simpa [mul_ite,ite_pow] using h.vector_sq (fun j => if l = j then 1 else 0)

lemma Op.row_sq (h : Op X c) (hc : 0 ≤ c) (v : W → ℝ) :
    ∑ l, (∑ i, X i l * v i)^2 ≤ c^2 * ∑ i, v i ^ 2 :=
  Op.vector_sq (Op.transpose h hc) v

lemma Op.masked [DecidableEq I] (h : Op X c) (hc : 0 ≤ c) (S : Finset I) :
    Op (Matrix.of fun i l => if l ∈ S then X i l else 0) c := by
  classical
  apply Op.of_action hc
  intro v
  have he := h.vector_sq (fun j => if j ∈ S then v j else 0)
  simp only [Matrix.of_apply,ite_mul,zero_mul]
  simp only [mul_ite,mul_zero] at he
  apply he.trans
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply sum_le_sum
  intro i _
  split
  · exact le_rfl
  · simpa using sq_nonneg (v i)

end Subthree.Frob
