import Subthree.CoarseCenter

/-! Use the normalizing operators of the fine cell on either coarse or fine responses. -/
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

def linCoeff (a : A) (v : V) := signal ρ (U.v a) B m v
def quadCoeff (a : A) (v : V) := signal ρ (productRows (U.u a) (U.u a)) B m v
def packed (a : A) (v : V) := packCoeff (U.linCoeff B ρ a v) (U.quadCoeff B ρ a v)

omit [Fintype V] in
lemma linCoeff_eq (a : A) (w : V) :
    U.linCoeff B ρ a w = whitening (U.lin a) δ * signal ρ z B m w :=
  signal_map ρ z B _ _ w

omit [Fintype V] in
lemma quadCoeff_eq (a : A) (w : V) :
    U.quadCoeff B ρ a w = Quad.kron (whitening (U.quad a) δ) (whitening (U.quad a) δ) *
      signal ρ (productRows y y) B m w := by
  rw [← signal_map,quadCoeff]
  simp only [productRows,kron_product]
  rfl

omit [Fintype V] in
lemma linCoeff_dist (a : A) (w : V) :
    ‖U.linCoeff B ρ a w - U.linCoeff B σ a w‖^2 ≤
      (1/δ) * ‖signal ρ z B m w - signal σ z B m w‖^2 := by
  rw [linCoeff_eq,linCoeff_eq,← Matrix.mul_sub]
  apply (pow_le_pow_left₀ (norm_nonneg _) (whitening_op (U.lin a) U.threshold _) 2).trans_eq
  rw [mul_pow,div_pow,one_pow,Real.sq_sqrt U.threshold.le]

end Coordinates

end Subthree.Frob.Residual.Retain
