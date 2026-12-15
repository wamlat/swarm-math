import Subthree.RetentionPairTensor

/-! The discarded coordinates at a cell have directional second moments at most the threshold divided by the scale. -/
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

lemma discard_analysis (δ : ℝ) :
    analysis μ (fun w => (1 - retained s δ)*y w) = (1 - s.E δ)*analysis μ y := by
  rw [analysis_map,Matrix.transpose_sub,Matrix.transpose_one,retained,Axes.symm,
    Matrix.mul_sub,Matrix.mul_one,← s.commute (sharp δ),Matrix.sub_mul,Matrix.one_mul,Spectrum.E]

lemma discard_variance (hn : 0 < n) (hd : 0 < δ) :
    Variance μ (fun w => (1 - retained s δ)*y w) (δ/n) := by
  apply Frob.Slots.variance_of_op (by positivity)
  rw [discard_analysis]
  intro _ _ M
  exact Op.transpose (s.E_compl hn hd) (by positivity) M

def restore (s : Spectrum (analysis μ y) n) := s.q.mat fun i => √(s.e i)

lemma restore_whitening (hd : 0 < δ) :
    restore s * whitening s δ = retained s δ := by
  rw [restore,whitening,← Axes.mul,retained]
  apply congrArg s.q.mat
  funext i
  unfold multiplier sharp
  split
  · next hh =>
    have ht := Real.sqrt_pos.mpr (hd.trans hh)
    field_simp
  rw [mul_zero]

lemma whitening_range (δ : ℝ) :
    retained s δ * whitening s δ = whitening s δ := by
  rw [retained,whitening,← Axes.mul]
  simp only [mul_comm (sharp δ _),Localize.multiplier_proj]

end Subthree.Frob.Residual.Retain
