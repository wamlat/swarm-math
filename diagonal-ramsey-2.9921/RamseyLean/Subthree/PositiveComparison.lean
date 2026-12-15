import Subthree.CompressionIdentity

/-! Trace, Frobenius norm and operator bounds follow the positive semidefinite order. -/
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

variable {A B : Matrix I I ℝ}

lemma trace_le (h : (B-A).PosSemidef) : A.trace ≤ B.trace := by
  have he := h.trace_nonneg
  rwa [Matrix.trace_sub,sub_nonneg] at he

lemma frob_le (ha : A.PosSemidef) (h : (B-A).PosSemidef) : ‖A‖ ≤ ‖B‖ := by
  have he := Ent.Normal.positive_pair ha h
  rw [inner_sub_right,real_inner_self_eq_norm_sq,sub_nonneg] at he
  rcases (norm_nonneg A).eq_or_lt with hz|hp
  · rw [← hz]
    exact norm_nonneg _
  apply le_of_mul_le_mul_left _ hp
  rw [← sq]
  exact he.trans (inner_le _ _)

lemma op_from_square (ha : A.PosSemidef) (hb : 0 ≤ b)
    (h : ∀ X : Matrix I Unit ℝ, ⟪X,A*X⟫ ≤ b*‖X‖^2) : Op A b := by
  obtain ⟨q⟩ := positive_root ha
  have ho : Op q.S (√b) := by
    apply Op.of_action (Real.sqrt_nonneg _)
    intro v
    have he := h (Tensor.vec v)
    rw [← q.gram,Matrix.mul_assoc,← move_left,real_inner_self_eq_norm_sq] at he
    simpa only [squares,Tensor.vec,Matrix.of_apply,Matrix.mul_apply,Real.sq_sqrt hb] using he
  intro L _ M
  have he := Op.trans ho (Real.sqrt_nonneg _) ho M
  rwa [Real.mul_self_sqrt hb,q.square] at he

lemma op_le (ha : A.PosSemidef) (h : (B-A).PosSemidef) (hb : 0 ≤ b) (ho : Op B b) :
    Op A b := by
  apply op_from_square ha hb
  intro X
  have he := positive_energy h X
  rw [Matrix.sub_mul,inner_sub_right,sub_nonneg] at he
  rw [real_inner_comm (B*X) X] at he
  rw [sq,← mul_assoc]
  exact he.trans ((inner_le _ _).trans (mul_le_mul_of_nonneg_right (ho X) (norm_nonneg _)))


end Residual

end Subthree.Frob
