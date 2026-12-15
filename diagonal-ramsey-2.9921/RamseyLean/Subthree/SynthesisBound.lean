import Subthree.MatrixStrength

/-! Bound the squared norm of a sum of matrix products by the left Gram sum of the family. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

lemma dual_sum (h : Op (sumGram A) b)
    (X : K → Matrix I L ℝ) (Y : Matrix J L ℝ) :
    ⟪∑ k, A k * X k,Y⟫ ^ 2 ≤ (∑ k, ‖X k‖^2) * (b*‖Y‖^2) := by
  have he : ∑ k, ‖(A k)ᵀ * Y‖^2 ≤ b*‖Y‖^2 := by
    have ho : Op (sumGram (fun k => ((A k)ᵀ)ᵀ)) b := by
      simp only [Matrix.transpose_transpose]
      exact h
    exact total_left (A := fun k => (A k)ᵀ) ho Y
  rw [sum_inner,← sq_abs]
  apply (pow_le_pow_left₀ (abs_nonneg _) (abs_sum_le_sum_abs _ _) 2).trans
  have hf (k : K) : |⟪A k * X k,Y⟫| ≤ ‖X k‖*‖(A k)ᵀ*Y‖ := by
    rw [move_left,← Real.norm_eq_abs]
    exact norm_inner_le_norm _ _
  apply (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _)
    (sum_le_sum fun k _ => hf k) 2).trans
  exact (sum_mul_sq_le_sq_mul_sq univ (fun k => ‖X k‖) (fun k => ‖(A k)ᵀ*Y‖)).trans
    (mul_le_mul_of_nonneg_left he (by positivity))

lemma synthesis (h : Op (sumGram A) b) (hb : 0 ≤ b) (X : K → Matrix I L ℝ) :
    ‖∑ k, A k * X k‖^2 ≤ b * ∑ k, ‖X k‖^2 := by
  let Y := ∑ k, A k * X k
  rcases (sq_nonneg ‖Y‖).eq_or_lt with hz|hp
  · exact hz.symm.trans_le (by positivity)
  have he := dual_sum h X Y
  rw [show (∑ k, A k * X k) = Y from rfl,real_inner_self_eq_norm_sq,sq (‖Y‖^2),
    ← mul_assoc,mul_comm _ b] at he
  exact le_of_mul_le_mul_right he hp

end Localize

end Residual

end Subthree.Frob
