import Subthree.RetentionWhiteMass

/-! The standardized covariance and its rank bound follow from the retained spectral projection. -/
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

variable (s : Spectrum (analysis μ y) n)

lemma whitened_cov (hn : 0 < n) (hd : 0 < δ) :
    Quad.cov μ (fun w => whitening s δ * y w) (fun _ => 1) =
      n⁻¹ • retained s δ := by
  rw [← analysis_right,analysis_map,show (whitening s δ)ᵀ = whitening s δ from s.q.symm _,
    ← (white_covariance s hd).gram,inv_smul_smul₀ hn.ne']

lemma retained_mass (hn : 0 < n) (hd : 0 < δ) (hy : ∀ w, ‖y w‖^2 ≤ C*n) :
    ‖retained s δ‖^2 ≤ C/δ * n^2 := by
  have hp := (white_covariance s hd).proj
  rw [← gram_columns,hp.symm,hp.square,← (white_covariance s hd).gram,
    Matrix.trace_smul,smul_eq_mul,gram_columns]
  have ht := Op.right (whitening_op s hd) (by positivity) (analysis μ y)
  apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ht 2) hn.le).trans
  rw [mul_pow,analysis_norm,div_pow,Real.sq_sqrt hd.le,one_pow]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (μ.mean_le hy)
    (one_div_nonneg.mpr hd.le)) hn.le).trans_eq (by ring)

end Subthree.Frob.Residual.Retain
