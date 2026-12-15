import Subthree.CoarseWhitening

/-! A single inverse cutoff controls the linear energy and its square controls the quadratic energy. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}
open Localize (whitening retained white_covariance whitening_op Isotropic multiplier)
variable [DecidableEq W] [DecidableEq I] [DecidableEq J]
variable {m k l : ℕ} {D : Split μ A}
namespace Coordinates
variable (U : Coordinates D y z m δ)
open Localize (productRows product_kernel kron_product)
open Pivot (column column_analysis)
variable (B : W → V → ℝ) (ρ σ : Weights W)

omit [Fintype V] in
lemma quadCoeff_dist (a : A) (w : V) :
    ‖U.quadCoeff B ρ a w - U.quadCoeff B σ a w‖^2 ≤
      (1/δ)^2 * ‖signal ρ (productRows y y) B m w - signal σ (productRows y y) B m w‖^2 := by
  have ho : Op (whitening (U.quad a) δ) (1/√δ) := whitening_op _ U.threshold
  rw [quadCoeff_eq,quadCoeff_eq,← Matrix.mul_sub]
  apply (pow_le_pow_left₀ (norm_nonneg _)
    (Quad.kron_op ho ho (by positivity) (by positivity) _) 2).trans_eq
  rw [← sq,mul_pow,div_pow,one_pow,Real.sq_sqrt U.threshold.le]

omit [Fintype V] in
lemma packed_dist (a : A) (v : V) :
    ‖U.packed B ρ a v - U.packed B σ a v‖^2 ≤
      (1/δ) * ‖signal ρ z B m v - signal σ z B m v‖^2 +
      (1/δ)^2 * ‖signal ρ (productRows y y) B m v - signal σ (productRows y y) B m v‖^2 := by
  rw [packed,packed,pack_sub,pack_norm]
  exact add_le_add (U.linCoeff_dist B ρ σ a v)
    ((half_le_self (sq_nonneg _)).trans (U.quadCoeff_dist B ρ σ a v))

end Coordinates

end Subthree.Frob.Residual.Retain
