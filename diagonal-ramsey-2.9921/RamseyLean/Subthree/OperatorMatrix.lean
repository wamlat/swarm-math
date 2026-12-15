import Subthree.Frobenius

/-! Test the operator norm by left multiplication on arbitrary
rectangular matrices. This gives the transposed inequality by duality. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def Op (A : Matrix I J ℝ) (c : ℝ) :=
  ∀ {K : Type} [Fintype K] (X : Matrix J K ℝ), ‖A*X‖ ≤ c*‖X‖

lemma inner_le (A B : Matrix I J ℝ) : ⟪A,B⟫ ≤ ‖A‖*‖B‖ := by
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact norm_inner_le_norm _ _

variable {A : Matrix I J ℝ} {B : Matrix J K ℝ} {a b : ℝ}

lemma Op.trans (h : Op A a) (ha : 0 ≤ a) (g : Op B b) : Op (A*B) (a*b) := by
  intro L _ X
  rw [Matrix.mul_assoc,mul_assoc]
  exact (h _).trans (mul_le_mul_of_nonneg_left (g X) ha)

lemma Op.transpose (h : Op A a) (ha : 0 ≤ a) : Op Aᵀ a := by
  intro K _ X
  let Y := Aᵀ*X
  have he : ‖Y‖ ^ 2 ≤ ‖X‖*(a*‖Y‖) := by
    have ht : ‖Y‖^2 = ⟪X,A*Y⟫ := by
      rw [← real_inner_self_eq_norm_sq]
      exact (move_left Aᵀ X Y).trans (by rw [Matrix.transpose_transpose])
    rw [ht]
    exact (inner_le _ _).trans (mul_le_mul_of_nonneg_left (h Y) (norm_nonneg _))
  rcases (norm_nonneg Y).eq_or_lt with hz|hp
  · exact hz.symm.trans_le (mul_nonneg ha (norm_nonneg _))
  apply le_of_mul_le_mul_right _ hp
  change ‖Y‖ * ‖Y‖ ≤ _
  rw [pow_two] at he
  exact he.trans_eq (by ring)

lemma Op.right (h : Op A a) (ha : 0 ≤ a) (X : Matrix K I ℝ) : ‖X*A‖ ≤ a*‖X‖ := by
  have hh := h.transpose ha Xᵀ
  rw [← Matrix.transpose_mul,Matrix.frobenius_norm_transpose,
    Matrix.frobenius_norm_transpose] at hh
  exact hh

lemma Op.weaken (h : Op A a) (hab : a ≤ b) : Op A b := by
  intro _ _ X
  exact (h X).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))

lemma Op.of_action (ha : 0 ≤ a) (h : ∀ v : J → ℝ,
    ∑ i, (∑ j, A i j * v j)^2 ≤ a^2 * ∑ j, (v j)^2) : Op A a := by
  intro K _ X
  apply le_of_sq_le_sq _ (by positivity)
  rw [norm_square,mul_pow,norm_square,sum_comm,sum_comm
    (f := fun j k => (X j k)^2),mul_sum]
  exact sum_le_sum fun k _ => h (fun j => X j k)

lemma Op.of_mixed {R : I → I → ℝ} (ha : 0 ≤ a) (h : Mixed.Op R a) : Op (Matrix.of R) a :=
  Op.of_action ha h

omit [Fintype J] in
lemma col_norm (A : Matrix I J ℝ) (j : J) : (Aᵀ*A) j j = ∑ i, (A i j)^2 := by
  simp only [Matrix.mul_apply,Matrix.transpose_apply,pow_two]

lemma gram_columns (A : Matrix I J ℝ) : (Aᵀ*A).trace = ‖A‖^2 := by
  rw [← inner_trace,real_inner_self_eq_norm_sq]

end Subthree.Frob
