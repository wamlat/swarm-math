import Subthree.RecoveryFeatureSpace

/-! On each cell the deviation of the row Gram matrix is controlled by the feature covariance. -/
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

def gap (a : A) :=
  Quad.cov (D.part a) (U.input a) (fun _ => 1) - featureModel (U.p a) (U.q a)

lemma p_proj (a : A) : IsProj (U.p a) :=
  (white_covariance (U.quad a) U.threshold).proj

lemma q_proj (a : A) : IsProj (U.q a) :=
  (white_covariance (U.lin a) U.threshold).proj

lemma fixes (a : A) :
    analysis (D.part a) (U.input a) * featureModel (U.p a) (U.q a) =
    analysis (D.part a) (U.input a) := by
  rw [← featureModel_symm (U.p_proj a) (U.q_proj a),← analysis_map]
  apply congrArg (analysis _)
  funext w
  apply featureModel_fixes (U.p_proj a)
  · rw [p,u,← Matrix.mul_assoc,whitening_range]
  rw [q,v,← Matrix.mul_assoc,whitening_range]

theorem gram_gap (a : A) :
    ‖encode (D.part a) (D.part a) (kernel (U.input a)) - (U.factors a).E 0‖ ≤
      ‖U.gap a‖ := by
  rw [← analysis_left,gap,← analysis_right]
  exact gram_compare (U.factors a) (U.fixes a)

end Coordinates

end Subthree.Frob.Residual.Retain
