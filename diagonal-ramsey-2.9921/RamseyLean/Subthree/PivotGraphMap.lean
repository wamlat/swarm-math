import Subthree.RunRestrictionFactor

/-! Exact matrix identities for centered graph actions and projected overlaps. -/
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

namespace Pivot
open Retain
variable {H G : Type} [Fintype H] [Fintype G]
  {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix K W ℝ} {e : I × J ≃ L}

lemma coded_action (μ : Weights W) (ν : Weights V) (L g : W → V → ℝ)
    (hz : ∀ w, ν.mean (L w) = 0) :
    encode μ ν L * (encode μ ν (fun v y => g v y - 1))ᵀ =
      encode μ μ (fun w v => Ent.action ν L (g v) w) := by
  rw [← flip_encode,← encode_comp]
  congr 1
  funext w v
  simp only [Weighted.comp,Weighted.flip,Ent.action,mul_sub,mul_one,Weights.mean_sub,hz,sub_zero]

lemma coded_normalized (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (s : ℝ) :
    encode μ ν L * (encode μ ν (fun v y => L v y / s))ᵀ =
      encode μ μ (Weighted.gram ν L s) := by
  rw [← flip_encode,← encode_comp]
  congr 1
  funext w v
  simp only [Weighted.comp,Weighted.flip,Weighted.gram_eq,div_eq_mul_inv,
    ← mul_assoc,Weights.mean_right]

lemma coded_difference (μ : Weights W) (ν : Weights V) (L g : W → V → ℝ) (s : ℝ)
    (hz : ∀ w, ν.mean (L w) = 0) (D : Matrix W W ℝ) :
    ((encode μ ν (fun v y => g v y - 1) - D * encode μ ν (fun v y => L v y / s)) *
      (encode μ ν L)ᵀ)ᵀ =
      encode μ μ (fun w v => Ent.action ν L (g v) w) -
      encode μ μ (Weighted.gram ν L s) * Dᵀ := by
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_sub,Matrix.transpose_mul,
    Matrix.mul_sub,← Matrix.mul_assoc,coded_action _ _ _ _ hz,coded_normalized]

end Pivot

end Residual

end Subthree.Frob
