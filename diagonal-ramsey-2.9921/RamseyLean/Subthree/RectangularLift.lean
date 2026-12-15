import Subthree.RectangularTotal

/-! The induced map on matrix space has bounded operator norm and at most linear Frobenius norm. -/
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

namespace SplitBounds
variable (h : SplitBounds A n D K₁)
include h

lemma lift_op : Op (liftFamily A) (K₁^2) := by
  apply op_of_cols (sq_nonneg _)
  intro z
  rw [← flat_norm (Equiv.refl _) (liftFamily A*z),← flat_norm (Equiv.refl _) z]
  change ‖Quad.flatten (liftFamily A*z)‖ ≤ K₁^2*‖Quad.flatten z‖
  let Y := Quad.flatten (liftFamily A*z)
  rcases (norm_nonneg Y).eq_or_lt with hz|hp
  · exact hz.symm.trans_le (by positivity)
  apply le_of_mul_le_mul_right _ hp
  change ‖Y‖*‖Y‖ ≤ _
  rw [← sq,← real_inner_self_eq_norm_sq]
  exact (congrArg (fun M => ⟪M,Y⟫) (family_action A z)).trans_le
    (family_pair_rect h.left h.right (sq_nonneg _) _ Y)

lemma lift_size : ‖liftFamily A‖ ≤ K₁*(n*D) := by
  rw [lift_norm]
  exact (Op.transpose h.centre h.pos.le _).trans
    (mul_le_mul_of_nonneg_left h.norm h.pos.le)

lemma left_size : ‖sumGram A‖ ≤ K₁*(n*D) := by
  have ht := trace_sumGram A
  have hp := sumGram_pos A
  obtain ⟨q⟩ := positive_root hp
  have hn : ‖q.S‖^2 = ‖table A‖^2 := by rw [← gram_columns,q.gram,ht]
  have he := q.op (sq_nonneg _) h.left q.S
  rw [q.square,Real.sqrt_sq h.pos.le] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hn).le.trans h.norm) h.pos.le)

end SplitBounds

end Localize

end Residual

end Subthree.Frob
