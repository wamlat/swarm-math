import Subthree.GraphBandCompact

/-! Move a test from the row side to the column side without increasing either of its two norms. -/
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

lemma square_right (X : Matrix I J ℝ) (Y : Matrix J K ℝ) :
    ‖X*Y‖^2 = ⟪X,X*(Y*Yᵀ)⟫ := by
  rw [← real_inner_self_eq_norm_sq,move_right,Matrix.mul_assoc]

lemma turn (Y : Matrix J K ℝ) :
    ∃ P : Matrix J K ℝ, Op P 1 ∧
      ∀ (I : Type) [Fintype I] (X : Matrix I J ℝ),
        ‖X*Y‖^2 = ‖X*P*Yᵀ‖^2 := by
  obtain ⟨P,hp,he⟩ := polar_gram Y
  refine ⟨P,hp,?_⟩
  intro I _ X
  rw [square_right,square_right,Matrix.transpose_transpose,he,move_right X P]
  simp only [Matrix.mul_assoc]

def Top (Y : Matrix J K ℝ) (r ε : ℝ) :=
  ∀ {I : Type} [Fintype I] (X : Matrix I J ℝ), Op X 1 → ‖X‖^2 ≤ r → ‖X*Y‖^2 ≤ ε

lemma Top.transpose (h : Top Y r ε) : Top Yᵀ r ε := by
  obtain ⟨P,hp,he⟩ := turn Yᵀ
  intro I _ X hx hn
  rw [he,Matrix.transpose_transpose]
  apply h _ (Op.compose_one hx hp)
  exact (pow_le_pow_left₀ (norm_nonneg _) ((Op.right hp zero_le_one X).trans_eq (one_mul _)) 2).trans hn

end Retain

end Residual

end Subthree.Frob
