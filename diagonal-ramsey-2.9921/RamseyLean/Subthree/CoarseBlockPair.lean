import Subthree.CoarseAttenuate

/-! Quantify the effect of the bounded fine-cell normalizations on column pair moments. -/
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

lemma lin_pair (ν : Weights V) (a : A) (p : ℕ) :
    pairMoment ν m (U.linCoeff B ρ a) p ≤
      ((1/√δ)^2)^(4*p) * pairMoment ν m (signal ρ z B m) p := by
  have hp : U.linCoeff B ρ a = fun v =>
      whitening (U.lin a) δ * signal ρ z B m v := funext (U.linCoeff_eq B ρ a)
  rw [hp]
  have hd := U.threshold
  exact pair_map (whitening_op _ hd) (by positivity) U.size.le ν _ p

lemma quad_pair (ν : Weights V) (a : A) (p : ℕ) :
    pairMoment ν m (U.quadCoeff B ρ a) p ≤
      ((1/√δ* (1/√δ))^2)^(4*p) * pairMoment ν m (signal ρ (productRows y y) B m) p := by
  have hp : U.quadCoeff B ρ a = fun v =>
      Quad.kron (whitening (U.quad a) δ) (whitening (U.quad a) δ) *
        signal ρ (productRows y y) B m v := funext (U.quadCoeff_eq B ρ a)
  rw [hp]
  have hd := U.threshold
  have ho : Op (whitening (U.quad a) δ) (1/√δ) := whitening_op _ hd
  exact pair_map (Quad.kron_op ho ho (by positivity) (by positivity)) (by positivity)
    U.size.le ν _ p

end Coordinates

end Subthree.Frob.Residual.Retain
