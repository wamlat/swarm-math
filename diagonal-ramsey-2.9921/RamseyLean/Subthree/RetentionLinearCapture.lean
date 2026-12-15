import Subthree.RetentionWhiteScale

/-! The discarded linear kernel has small squared error, with no dependence on the number of cells or ambient dimension. -/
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

variable (D : Split μ A) (z : W → Vec J) (s : ∀ a, Spectrum (analysis (D.part a) z) n)

def linearFit (δ : ℝ) (i v : W) :=
  ⟪(restore (s (D.tag v)))ᵀ * z i,whitening (s (D.tag v)) δ * z v⟫

lemma linear_difference (hd : 0 < δ) (i v : W) :
    Tensor.kernel z i v - linearFit D z s δ i v =
      ⟪(1 - retained (s (D.tag v)) δ)*z v,z i⟫ := by
  rw [linearFit,Tensor.kernel,move_left,Matrix.transpose_transpose,← Matrix.mul_assoc,restore_whitening _ hd,
    Matrix.sub_mul,Matrix.one_mul,real_inner_comm (z i) (_ - _),inner_sub_right]

theorem discard_linear (hn : 0 < n) (hd : 0 < δ) (hz : ∀ i, ‖z i‖^2 ≤ C*n) :
    μ.mean (fun i => μ.mean fun v =>
      (Tensor.kernel z i v - linearFit D z s δ i v)^2) ≤ C*δ := by
  apply μ.mean_le
  intro i
  simp only [linear_difference D z s hd]
  rw [D.total (fun a v => ⟪(1 - retained (s a) δ)*z v,z i⟫^2)]
  apply D.law.mean_le
  intro a
  apply (discard_variance (s a) hn hd (z i)).trans
  exact (mul_le_mul_of_nonneg_left (hz i) (div_nonneg hd.le hn.le)).trans_eq (by field_simp)

end Subthree.Frob.Residual.Retain
