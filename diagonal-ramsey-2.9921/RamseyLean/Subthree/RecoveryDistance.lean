import Subthree.MatrixTransfer

/-! A Frobenius perturbation of the output loses at most the squared operator bound times the squared distance under the adjoint. -/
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

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

omit [Fintype I] [Fintype J] in
lemma vector_sub (X Y : Matrix I I ℝ) :
    vectorize (X-Y) = vectorize X - vectorize Y := rfl

lemma SplitBounds.pull_distance (h : SplitBounds A n D K₁) (Q U : Matrix J J ℝ) :
    ‖pull A Q - pull A U‖ ≤ K₁^2 * ‖Q-U‖ := by
  rw [← vectorize_norm,vector_sub,pull_vec,pull_vec,← Matrix.mul_sub,← vector_sub,
    ← vectorize_norm (Q-U)]
  exact Op.transpose h.lift_op (sq_nonneg _) _

lemma SplitBounds.recovery_distance (h : SplitBounds A n D K₁) (Q U : Matrix J J ℝ) :
    ‖pull A Q‖^2 ≤ 2*‖pull A U‖^2 + 2*K₁^4*‖Q-U‖^2 := by
  have hn := norm_sub_le (pull A Q - pull A U) (-pull A U)
  rw [sub_neg_eq_add,sub_add_cancel,norm_neg] at hn
  have hp := h.pull_distance Q U
  apply (pow_le_pow_left₀ (norm_nonneg _) (hn.trans (add_le_add hp le_rfl)) 2).trans
  nlinarith only [sq_nonneg (K₁^2*‖Q-U‖ - ‖pull A U‖)]

lemma recovery_eq (μ : Weights W) (A : K → Matrix J I ℝ) (x : W → Vec I) :
    recovery μ A x = μ.mean (fun i => ‖pull A (output A (x i))‖^2) := by
  rw [recovery,meanEnergy]
  apply congrArg μ.mean
  funext i
  rw [← vectorize_norm,pull_vec,output_vec,Matrix.mul_assoc]
  rfl

end Localize

end Residual

end Subthree.Frob
