import Subthree.SignProjection

/-! Two positive matrices with small inner product concentrate on complementary subspaces. -/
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

variable {H G P : Matrix J J ℝ} {F : Matrix I J ℝ}

lemma projected_square (hp : IsProj P) (X : Matrix I J ℝ) : ‖X*P‖^2 = ⟪X,X*P⟫ := by
  rw [square_right,hp.symm,hp.square]

lemma positive_side (hg : G.PosSemidef) (hp : IsProj P)
    (hs : ((H-G)*P).PosSemidef) : ‖G*P‖^2 ≤ ⟪H*P,G⟫ := by
  have hv := Ent.Normal.positive_pair hs hg
  rw [Matrix.sub_mul,inner_sub_left,real_inner_comm G (G*P)] at hv
  rw [projected_square hp]
  exact sub_nonneg.mp hv

lemma separate_positive [DecidableEq J] (hh : H.PosSemidef) (hg : G.PosSemidef) :
    ∃ P : Matrix J J ℝ, IsProj P ∧ ‖H*(1-P)‖^2 + ‖G*P‖^2 ≤ ⟪H,G⟫ := by
  have ht : (H-G)ᵀ = H-G := by rw [Matrix.transpose_sub,positive_symm hh,positive_symm hg]
  obtain ⟨P,hp,h₁,h₂⟩ := sign_projection ht
  rw [neg_sub] at h₂
  refine ⟨P,hp,(add_le_add (positive_side hh hp.compl h₂) (positive_side hg hp h₁)).trans_eq ?_⟩
  rw [real_inner_comm H (G*(1-P)),move_right H P,hp.symm,← inner_add_right,
    ← Matrix.mul_add,sub_add_cancel,Matrix.mul_one]

end Retain

end Residual

end Subthree.Frob
