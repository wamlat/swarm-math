import Subthree.WeakTrace

/-! Cut a matrix on its coefficient space. Control the error in
squared Frobenius norm by the sum of fourth powers of its singular
values. The cut is multiplication on the right by a contraction. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma gram_contraction (T : Matrix I J ℝ) {D : Matrix J J ℝ} (hd : Op D 1) :
    ‖(T*D)ᵀ*(T*D)‖ ≤ ‖Tᵀ*T‖ := by
  rw [Orth.rotate_gram]
  apply (Op.right hd zero_le_one _).trans
  rw [one_mul]
  exact (Op.transpose hd zero_le_one _).trans_eq (one_mul _)

lemma column_cut [DecidableEq J] {T : Matrix I J ℝ} {d : J → ℝ}
    (hd : Tᵀ*T = Matrix.diagonal d) (hp : ∀ i, 0 ≤ d i) {c : ℝ} (hc : 0 ≤ c) :
    ∃ E : Matrix J J ℝ, Op E 1 ∧ Op (T*E) (√c) ∧ c*‖T*E-T‖^2 ≤ ‖Tᵀ*T‖^2 := by
  let e i := if d i ≤ c then (1:ℝ) else 0
  refine ⟨Matrix.diagonal e,?_,?_,?_⟩
  · apply Op.diag zero_le_one
    intro i
    unfold e
    split <;> simp
  · apply Op.of_gram hc
    rw [scaled_gram hd]
    apply Op.diag hc
    intro i
    unfold e
    split
    · simpa only [one_mul,mul_one,abs_of_nonneg (hp i)] using (by assumption : d i ≤ c)
    simpa using hc
  have he : T*Matrix.diagonal e-T = T*Matrix.diagonal (fun i => e i-1) := by
    rw [← Matrix.diagonal_sub,Matrix.diagonal_one,Matrix.mul_sub,Matrix.mul_one]
  rw [he,← gram_columns,scaled_gram hd,Matrix.trace_diagonal,hd,diag_norm,mul_sum]
  refine sum_le_sum fun i _ => ?_
  unfold e
  split
  · simpa using sq_nonneg (d i)
  next hn =>
    simpa [pow_two] using mul_le_mul_of_nonneg_right (not_le.mp hn).le (hp i)

theorem fourth_cut (T : Matrix I J ℝ) {c : ℝ} (hc : 0 ≤ c) :
    ∃ D : Matrix J J ℝ, Op D 1 ∧ Op (T*D) (√c) ∧ c*‖T*D-T‖^2 ≤ ‖Tᵀ*T‖^2 := by
  classical
  obtain ⟨Q,d,hq,hd,hp⟩ := gram_basis T
  obtain ⟨E,he,ht,hf⟩ := column_cut hd hp hc
  refine ⟨Q*E*Qᵀ,?_,?_,?_⟩
  · intro K _ X
    simpa only [Matrix.transpose_transpose] using hq.transpose.rotate zero_le_one he X
  · rw [← Matrix.mul_assoc,← Matrix.mul_assoc]
    intro K _ X
    simpa only [mul_one] using Op.trans ht (Real.sqrt_nonneg _) hq.transpose.isometry X
  have h : T*(Q*E*Qᵀ)-T = (T*Q*E-T*Q)*Qᵀ := by
    rw [Matrix.sub_mul,Matrix.mul_assoc T Q Qᵀ,hq.right,Matrix.mul_one]
    simp only [Matrix.mul_assoc]
  rw [h,hq.transpose.norm_right]
  rwa [Orth.rotate_gram,hq.norm_right,hq.transpose.norm_left] at hf

end Subthree.Frob
