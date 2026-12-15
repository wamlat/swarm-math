import Subthree.CoarseAction

/-! On one cell, the error in evaluating the first order polynomial is controlled by the coefficient error and its pair norm. -/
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

lemma polar_columns (ν : Weights V) (a : A) (X : V → Vec (Feature I J)) :
    ‖(analysis ν X)ᵀ - (unitPart (U.factors a))ᵀ * encode (D.part a) ν B‖^2 =
      ν.mean fun v => ‖X v - U.target B a v‖^2 := by
  unfold target
  rw [← analysis_norm,Pivot.analysis_sub,analysis_map,column_analysis,transpose_transpose,
    ← Matrix.frobenius_norm_transpose (analysis ν X - _),Matrix.transpose_sub,transpose_mul,
    transpose_transpose]

theorem cell_action (ν : Weights V) (a : A) (X : V → Vec (Feature I J)) :
    ‖encode (D.part a) ν (fun w v => ⟪U.input a w,X v⟫) -
      (U.factors a).E 0 * encode (D.part a) ν B‖^2 ≤
      2 * (U.delta a * (m * pairingNorm ν X)) +
      2 * ν.mean (fun v => ‖X v - U.target B a v‖^2) := by
  rw [encode_pair]
  apply (polar_action (U.factors a) (U.fixes a) _ _).trans_eq
  rw [polar_columns,transpose_transpose,← gram_norm (analysis ν X),analysis_left,
    analysis_right,delta,gap,pairingNorm]
  have hn := U.size
  field_simp

end Coordinates

end Subthree.Frob.Residual.Retain
