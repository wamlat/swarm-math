import Subthree.TransferOrder

/-! A bound on the left Gram sum controls the operator norm on all positive inputs. -/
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

lemma transfer_op (hp : X.PosSemidef) (hx : Op X τ) (ht : 0 ≤ τ)
    (hl : Op (sumGram A) b) (hb : 0 ≤ b) :
    Op (transfer A X) (τ*b) := by
  apply op_from_square (transfer_positive _ hp) (mul_nonneg ht hb)
  intro v
  rw [transfer,Matrix.sum_mul,inner_sum,mul_assoc]
  have ho : Op (sumGram (fun k => ((A k)ᵀ)ᵀ)) b := by
    simp only [Matrix.transpose_transpose]
    exact hl
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (total_left (A := fun k => (A k)ᵀ) ho v) ht)
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  rw [Matrix.mul_assoc,Matrix.mul_assoc,real_inner_comm,move_left,sq,← mul_assoc]
  exact (inner_le _ _).trans (mul_le_mul_of_nonneg_right (hx _) (norm_nonneg _))

lemma SplitBounds.pull_op (h : SplitBounds A n D K₁) (hp : U.PosSemidef)
    (hu : Op U τ) (ht : 0 ≤ τ) :
    Op (pull A U) (τ*K₁^2) :=
  transfer_op hp hu ht h.right (sq_nonneg _)

lemma SplitBounds.pull_trace (h : SplitBounds A n D K₁) (hp : U.PosSemidef) :
    (pull A U).trace ≤ K₁^2*U.trace := by
  apply transfer_trace _ hp
  simp only [Matrix.transpose_transpose]
  exact h.left

lemma SplitBounds.pull_square (h : SplitBounds A n D K₁) (hp : U.PosSemidef)
    (hu : Op U τ) (ht : 0 ≤ τ) :
    ‖pull A U‖^2 ≤ τ*K₁^4*U.trace := by
  have he := positive_dual (transfer_positive (fun k => (A k)ᵀ) hp) (h.pull_op hp hu ht)
  change ⟪pull A U,pull A U⟫ ≤ _ at he
  rw [real_inner_self_eq_norm_sq] at he
  exact (he.trans (mul_le_mul_of_nonneg_left (h.pull_trace hp) (by positivity))).trans_eq (by ring)

end Localize

end Residual

end Subthree.Frob
