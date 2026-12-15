import Subthree.RetentionCapture

/-! Apply the two bounded normalizations to the unscaled joint coordinates and their block covariance. -/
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

def change (a : A) := diagonalMap (whitening (U.quad a) δ) (whitening (U.lin a) δ)

def normalized (a : A) := stacked (U.u a) (U.v a)

def modelCov (a : A) :=
  pairTensor (diagonalMap ((√(m:ℝ))⁻¹ • U.p a) ((m:ℝ)⁻¹ • U.q a))

lemma change_op (a : A) : Op (U.change a) (1/√δ) :=
  diagonal_op (whitening_op _ U.threshold) (whitening_op _ U.threshold) (by positivity)

lemma change_rows (a : A) (w : W) :
    U.change a * stacked y z w = U.normalized a w :=
  diagonal_vec _ _ _ _

lemma change_cov (a : A) :
    amplify Bool (U.change a) * meanVec (D.part a) (fun w => independent (y w) (z w)) =
      U.modelCov a := by
  rw [change,independent_map,whitened_cov _ (Real.sqrt_pos.mpr U.size) U.threshold,
    whitened_cov _ U.size U.threshold]
  rfl

def modelMoment (A' : Type) [Fintype A'] [DecidableEq A'] (a : A) :=
  Wick.gaussian A' (U.modelCov a)

def deviation (A' : Type) [Fintype A'] [DecidableEq A'] (a : A) (w : W → ℝ) :=
  moment (D.part a) (fun v => word fun _ : A' => U.normalized a v) w -
    (D.part a).mean w • U.modelMoment A' a


end Coordinates

end Subthree.Frob.Residual.Retain
