import Subthree.TwoLegSquare

/-! Two free inputs on opposite branches cost at most the squared operator bound times the common fourth power estimate. -/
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
  {U H : Type} [Fintype U] [Fintype H]

lemma ThreeOps.two_leg (h : ThreeOps μ n x y z b) (M : Matrix J L ℝ) (N : Matrix K U ℝ) :
    ‖form μ n x y z * Quad.kron M N‖^2 ≤ b^2*(‖M*Mᵀ‖*‖N*Nᵀ‖) := by
  classical
  rw [two_leg_square]
  apply (inner_le _ _).trans
  rw [leg_left,leg_right,Matrix.transpose_mul,Matrix.transpose_transpose,
    Matrix.transpose_mul,Matrix.transpose_transpose]
  exact (mul_le_mul (Op.right h.second h.cost _) (Op.right h.third h.cost _)
    (norm_nonneg _) (mul_nonneg h.cost (norm_nonneg _))).trans_eq (by ring)

lemma ThreeOps.two_leg_mean (h : ThreeOps μ n x y z b)
    {X : W → Matrix J L ℝ} {Y : W → Matrix K U ℝ}
    (hx : quartic μ X ≤ a) (hy : quartic μ Y ≤ a) :
    μ.mean (fun i => ‖form μ n x y z * Quad.kron (X i) (Y i)‖^2) ≤ b^2*a := by
  apply (μ.mean_mono fun i => h.two_leg (X i) (Y i)).trans
  rw [Weights.mean_scale]
  exact mul_le_mul_of_nonneg_left (quartic_pair hx hy) (sq_nonneg _)

end Localize

end Residual

end Subthree.Frob
