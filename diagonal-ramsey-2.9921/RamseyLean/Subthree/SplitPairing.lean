import Subthree.TwoSlotGram

/-! Split a matrix pairing into a small retained part and a term involving the operator norm of the primitive test. -/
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

namespace Retain
variable {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix I J ℝ} {Y : Matrix J K ℝ} {A : Matrix I J ℝ} {Z : Matrix K L ℝ}

lemma test_split [DecidableEq I] {P G : Matrix I I ℝ} (hp : IsProj P)
    (hx : Op X a) (ha : 0 ≤ a) {Q : Matrix J I ℝ} (hq : Op Q 1) (ht : ‖P*G*Qᵀ‖ ≤ ε) :
    |⟪G,X*Q⟫| ≤ ε*‖X‖ + ‖G‖*(a*‖1-P‖) := by
  have he : G = P*G + (1-P)*G := by rw [Matrix.sub_mul,Matrix.one_mul]; abel
  have hl : |⟪P*G,X*Q⟫| ≤ ε*‖X‖ := by
    rw [real_inner_comm,move_right,← Real.norm_eq_abs]
    exact (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ht (norm_nonneg _)).trans_eq
      (mul_comm _ _))
  have hh : |⟪(1-P)*G,X*Q⟫| ≤ ‖G‖*(a*‖1-P‖) := by
    rw [move_left,hp.compl.symm,← Matrix.mul_assoc,← Real.norm_eq_abs]
    apply (norm_inner_le_norm _ _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (Op.right hq zero_le_one _).trans (by rw [one_mul]; exact Op.right hx ha _)
  conv_lhs => rw [he,inner_add_left]
  exact (abs_add_le _ _).trans (add_le_add hl hh)

lemma transport (P : Matrix I J ℝ) (G : Matrix J J ℝ) (U : Matrix I K ℝ)
    (Q : Matrix K I ℝ) :
    ⟪P*G*Pᵀ,U*Q⟫ = ⟪G,(Pᵀ*U)*(Q*P)⟫ := by
  rw [move_right,move_left,Matrix.transpose_transpose]
  simp only [Matrix.mul_assoc]

end Retain

end Residual

end Subthree.Frob
