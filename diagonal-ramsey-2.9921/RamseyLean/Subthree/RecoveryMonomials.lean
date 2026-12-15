import Subthree.RecoveryFeatureCross

/-! Pass the spectral normalizations to the outside of the cross moments. -/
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
open Localize (prodVec productRows kron_product)
variable (x : W → Vec K)

lemma linear_cross (a : A) :
    ‖cross (D.part a) x (U.v a)‖^2 ≤ (1/δ) * ‖cross (D.part a) x z‖^2 := by
  have h := cross_map (by positivity) (whitening_op (U.lin a) U.threshold) (D.part a) x z
  rwa [div_pow,one_pow,Real.sq_sqrt U.threshold.le] at h

lemma square_cross (a : A) :
    ‖cross (D.part a) x (productRows (U.u a) (U.u a))‖^2 ≤
      (1/δ)^2 * ‖cross (D.part a) x (productRows y y)‖^2 := by
  have ht : Op (whitening (U.quad a) δ) (1/√δ) := whitening_op _ U.threshold
  have h := cross_map (by positivity) (Quad.kron_op ht ht (by positivity) (by positivity))
    (D.part a) x (productRows y y)
  rw [← sq,div_pow,one_pow,Real.sq_sqrt U.threshold.le] at h
  simp only [productRows,kron_product] at h
  exact h

end Coordinates

end Subthree.Frob.Residual.Retain
