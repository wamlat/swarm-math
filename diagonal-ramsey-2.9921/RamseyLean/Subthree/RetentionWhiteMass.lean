import Subthree.RetentionWhiteLow

/-! On an array with few occupied columns the discarded trace is uniformly small under every conditioning. -/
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

lemma mask_square (S : Finset I) : ‖Quad.maskOn S‖^2 = S.card := by
  rw [Quad.maskOn,diag_norm]
  simp

omit [DecidableEq W] in
lemma analysis_mask (μ : Weights W) (S : Finset I)
    (hy : ∀ w j, j ∉ S → y w j () = 0) :
    analysis μ y * Quad.maskOn S = analysis μ y := by
  ext w j
  rw [Quad.maskOn,Matrix.mul_diagonal]
  by_cases hj : j ∈ S
  · rw [ite_eq_left hj,mul_one]
  simp [analysis,Frob.rows,hj,hy w j hj]

lemma discard_energy (s : Spectrum (analysis μ y) n) (hn : 0 < n) (hd : 0 < δ)
    {m k : ℕ} (hy : Quad.Occupies y m k) :
    μ.mean (fun w => ‖(1 - retained s δ) * y w‖^2) ≤ δ/n * (k*m:ℕ) := by
  obtain ⟨S,hS,hy⟩ := hy
  rw [← analysis_norm,discard_analysis]
  have ht := s.E_compl hn hd (Quad.maskOn S)
  rw [Matrix.mul_assoc,analysis_mask μ S hy] at ht
  apply (pow_le_pow_left₀ (norm_nonneg _) ht 2).trans
  rw [mul_pow,Real.sq_sqrt (by positivity),mask_square]
  exact mul_le_mul_of_nonneg_left (by exact_mod_cast hS) (by positivity)

end Subthree.Frob.Residual.Retain
