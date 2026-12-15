import Subthree.RetentionModelBound

/-! On positive mass cells the normalized moment discrepancy is the image of the unnormalized discrepancy. -/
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

variable {B : Type} [Fintype B] [DecidableEq B]

lemma change_moment (B : Type) [Fintype B] [DecidableEq B] (a : A) (w : W → ℝ) :
    amplify B (U.change a) * moment (D.part a)
        (fun v => word fun _ : B => stacked y z v) w =
      moment (D.part a) (fun v => word fun _ : B => U.normalized a v) w := by
  rw [amplify_moment]
  simp only [change_rows]

lemma model_transform (B : Type) [Fintype B] [DecidableEq B] (a : A) :
    amplify B (U.change a) * Wick.gaussian B
      (meanVec (D.part a) (fun w => independent (y w) (z w))) = U.modelMoment B a := by
  rw [amplify_gaussian,change_cov,modelMoment]

lemma amplify_discrepancy (B : Type) [Fintype B] [DecidableEq B] (a : A) (w : W → ℝ) :
    amplify B (U.change a) * (moment (D.part a)
      (fun v => word fun _ : B => stacked y z v) w - (D.part a).mean w • Wick.gaussian B
        (meanVec (D.part a) (fun v => independent (y v) (z v)))) = U.deviation B a w := by
  rw [Matrix.mul_sub,Matrix.mul_smul,change_moment,model_transform,deviation]

lemma amplify_norm (B : Type) [Fintype B] [DecidableEq B] (a : A) (t : Vec (B → I ⊕ J)) :
    ‖amplify B (U.change a)*t‖ ≤ (1/√δ)^Fintype.card B * ‖t‖ :=
  amplify_op B (U.change_op a) (by positivity) t


end Coordinates

end Subthree.Frob.Residual.Retain
