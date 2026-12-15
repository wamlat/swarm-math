import Subthree.GramTail

/-! Approximation of a product by an operator of bounded norm,
from approximation of the two coefficient Gram matrices. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem clip (T : Matrix I J ℝ) {F : Matrix J J ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : Op F c) :
    ∃ A : Matrix I J ℝ, Op A (√(2*c)) ∧ ‖Aᵀ*A‖ ≤ ‖Tᵀ*T‖ ∧
      ‖(T-A)ᵀ*(T-A)‖ ≤ 2 * ‖Tᵀ*T - F‖ := by
  classical
  obtain ⟨Q,d,hq,hd,hp⟩ := gram_basis T
  obtain ⟨A,ha,hg,he⟩ := clip_columns hd hp hc (hq.rotate hc hf)
  rw [Orth.rotate_gram,hq.norm_right,hq.transpose.norm_left] at hg
  rw [Orth.rotate_gram Q T,hq.rotate_diff] at he
  refine ⟨A*Qᵀ,?_,?_,?_⟩
  · intro K _ X
    simpa only [mul_one] using Op.trans ha (Real.sqrt_nonneg _) hq.transpose.isometry X
  · rwa [Orth.rotate_gram,hq.transpose.norm_right,hq.transpose.transpose.norm_left]
  have ht : T - A*Qᵀ = (T*Q - A)*Qᵀ := by
    rw [Matrix.sub_mul,Matrix.mul_assoc,hq.right,Matrix.mul_one]
  rw [ht,Orth.rotate_gram,hq.transpose.norm_right,hq.transpose.transpose.norm_left]
  exact he

lemma difference_bound (T A : Matrix I J ℝ) (S B : Matrix K J ℝ) :
    ‖T*Sᵀ-A*Bᵀ‖^2 ≤
    2 * (‖(T-A)ᵀ*(T-A)‖*‖Sᵀ*S‖ + ‖Aᵀ*A‖*‖(S-B)ᵀ*(S-B)‖) := by
  have h : T*Sᵀ-A*Bᵀ = (T-A)*Sᵀ + A*(S-B)ᵀ := by
    rw [Matrix.sub_mul,Matrix.transpose_sub,Matrix.mul_sub]; abel
  rw [h]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  nlinarith only [sq_nonneg (‖(T-A)*Sᵀ‖ - ‖A*(S-B)ᵀ‖),cross_bound (T-A) S,cross_bound A (S-B)]

theorem clip_product (T : Matrix I J ℝ) (S : Matrix K J ℝ)
    {F G : Matrix J J ℝ} {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hf : Op F c) (hg : Op G d) :
    ∃ V : Matrix I K ℝ, Op V (√(2*c) * √(2*d)) ∧
      ‖T*Sᵀ-V‖^2 ≤ 4 * (‖Tᵀ*T-F‖*‖Sᵀ*S‖ + ‖Tᵀ*T‖*‖Sᵀ*S-G‖) := by
  obtain ⟨A,ha,h₁,h₂⟩ := clip T hc hf
  obtain ⟨B,hb,_,h₃⟩ := clip S hd hg
  refine ⟨A*Bᵀ,Op.trans ha (Real.sqrt_nonneg _) (Op.transpose hb (Real.sqrt_nonneg _)),?_⟩
  refine (difference_bound T A S B).trans ?_
  calc
    _ ≤ 2 * (2*‖Tᵀ*T-F‖*‖Sᵀ*S‖ + ‖Tᵀ*T‖*(2*‖Sᵀ*S-G‖)) := by gcongr
    _ = _ := by ring

end Subthree.Frob
