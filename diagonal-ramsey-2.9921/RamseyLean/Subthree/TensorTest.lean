import Subthree.TensorVector

/-! Testing a flattening on unit columns detects failure of an
operator bound. This also covers empty coordinate spaces. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
namespace Tensor

lemma op_of_frob (A : Matrix I J ℝ) : Op A ‖A‖ := by
  apply Op.of_action (norm_nonneg _)
  intro v
  rw [norm_square,sum_mul]
  exact sum_le_sum fun i _ => sum_mul_sq_le_sq_mul_sq univ (A i) v

lemma op_of_cols {A : Matrix I J ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ y : Vec J, ‖A*y‖ ≤ c*‖y‖) : Op A c := by
  apply Op.of_action hc
  intro v
  have hu := pow_le_pow_left₀ (norm_nonneg _) (h (vec v)) 2
  simpa only [squares,mul_pow,vec,Matrix.mul_apply,Matrix.of_apply] using hu

lemma unit_value {x : Vec I} (hx : 0 < ‖x‖) :
    ‖‖x‖⁻¹ • x‖ = 1 ∧ ⟪x,‖x‖⁻¹ • x⟫ = ‖x‖ := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hx.ne',
    real_inner_smul_right,real_inner_self_eq_norm_sq,pow_two,← mul_assoc,
    inv_mul_cancel₀ hx.ne',one_mul]
  trivial

lemma witness (e : I × J ≃ K) (z : Vec K) {c : ℝ} (hc : 0 ≤ c)
    (h : ¬ Op (flat e z) c) :
    ∃ x : Vec I, ∃ y : Vec J, ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ c < ⟪z,box e x y⟫ := by
  obtain ⟨v,hv⟩ := not_forall.mp (mt (op_of_cols hc) h)
  replace hv := lt_of_not_ge hv
  have hp : 0 < ‖v‖ := by
    by_contra! he
    rw [norm_le_zero_iff.mp he] at hv
    simp at hv
  let y := ‖v‖⁻¹ • v
  have hu : c < ‖flat e z * y‖ := by
    dsimp [y]
    rw [Matrix.mul_smul, norm_smul, Real.norm_of_nonneg (by positivity),
      lt_inv_mul_iff₀ hp,mul_comm]
    exact hv
  have hh := unit_value (hc.trans_lt hu)
  exact ⟨_,y,hh.1,(unit_value hp).1,by rw [box_test,hh.2]; exact hu⟩

end Tensor
end Subthree.Frob
