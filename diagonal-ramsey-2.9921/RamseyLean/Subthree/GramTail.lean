import Subthree.DiagonalMatrix

/-! Discard the columns of an orthogonal family whose squared length exceeds
twice an operator bound on an approximating matrix. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq J] {T : Matrix I J ℝ} {d : J → ℝ}

lemma scaled_gram (hd : Tᵀ*T = Matrix.diagonal d) (e : J → ℝ) :
    (T*Matrix.diagonal e)ᵀ*(T*Matrix.diagonal e) =
      Matrix.diagonal (fun i => e i * d i * e i) := by
  rw [Orth.rotate_gram,Matrix.diagonal_transpose,hd,Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]

lemma gram_tail {F : Matrix J J ℝ} {c : ℝ} (hf : Op F c) (hp : ∀ i, 0 ≤ d i) :
    ‖Matrix.diagonal (fun i => if d i ≤ 2*c then 0 else d i)‖ ≤
      2 * ‖Matrix.diagonal d - F‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [diag_norm,mul_pow]
  apply le_trans _ (mul_le_mul_of_nonneg_left (diag_le _) (sq_nonneg _))
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [Matrix.sub_apply,Matrix.diagonal_apply_eq]
  split
  · rw [zero_pow (by decide : 2 ≠ 0)]
    positivity
  next hn =>
    have hi := (le_abs_self _).trans (Op.entry hf i i)
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hp i) (by linarith) _

theorem clip_columns (hd : Tᵀ*T = Matrix.diagonal d) (hp : ∀ i, 0 ≤ d i)
    {F : Matrix J J ℝ} {c : ℝ} (hc : 0 ≤ c) (hf : Op F c) :
    ∃ A : Matrix I J ℝ, Op A (√(2*c)) ∧ ‖Aᵀ*A‖ ≤ ‖Tᵀ*T‖ ∧
      ‖(T-A)ᵀ*(T-A)‖ ≤ 2 * ‖Tᵀ*T - F‖ := by
  let e (i : J) := if d i ≤ 2*c then (1:ℝ) else 0
  have he : (T*Matrix.diagonal e)ᵀ*(T*Matrix.diagonal e) =
      Matrix.diagonal (fun i => if d i ≤ 2*c then d i else 0) := by
    rw [scaled_gram hd]
    congr 1
    funext i
    unfold e
    split <;> simp
  have ht : T - T*Matrix.diagonal e = T*Matrix.diagonal (fun i => 1-e i) := by
    rw [← Matrix.diagonal_sub,Matrix.diagonal_one,Matrix.mul_sub,Matrix.mul_one]
  have hr : (T - T*Matrix.diagonal e)ᵀ*(T - T*Matrix.diagonal e) =
      Matrix.diagonal (fun i => if d i ≤ 2*c then 0 else d i) := by
    rw [ht,scaled_gram hd]
    congr 1
    funext i
    unfold e
    split <;> simp
  refine ⟨T*Matrix.diagonal e,?_,?_,?_⟩
  · apply Op.of_gram (by positivity)
    rw [he]
    apply Op.diag (by positivity)
    intro i
    split
    · rwa [abs_of_nonneg (hp i)]
    rw [abs_zero]
    positivity
  · rw [he,hd]
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [diag_norm,diag_norm]
    refine sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    simpa using sq_nonneg (d i)
  rw [hr,hd]
  exact gram_tail hf hp

end Subthree.Frob
