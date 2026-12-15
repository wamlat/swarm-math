import Subthree.RetentionPivotSquare

/-! Uniform approximation of a square by a quadratic form in the standardized pivot coordinates. -/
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
variable {m k l : ℕ} {x : W → Vec J} {M : Matrix J I ℝ}

variable (D : Split μ A) (x : W → Vec J) (y : W → Vec I)
  (s : ∀ a, Spectrum (analysis (D.part a) y) (√(m:ℝ)))

def squareFit (M : Matrix J I ℝ) (δ : ℝ) (i v : W) :=
  ⟪x i,M * (restore (s (D.tag v)) * (whitening (s (D.tag v)) δ * y v))⟫^2

omit [DecidableEq J] in
theorem discard_quadratic (hx : Quad.SG μ x m k C) (hy : Quad.SG μ y m l b)
    (hm : Op M 1) (hd : 0 < δ) :
    μ.avg (fun i v => (⟪x i,M*y v⟫^2 - squareFit D x y s M δ i v)^2) ≤
      16*C^2*b*l*δ := by
  have ht : 0 < (m:ℝ) := by exact_mod_cast hx.power
  have hn := Real.sqrt_pos.mpr ht
  have hb := zero_le_one.trans hy.one
  rw [Weights.avg_columns]
  unfold squareFit
  simp_rw [← Matrix.mul_assoc (restore _),restore_whitening _ hd]
  apply (μ.mean_mono (fun v => projected_square_error hx hm
    (white_covariance (s (D.tag v)) hd).proj (y v) (hy.length v))).trans
  rw [Weights.mean_scale,D.total (fun a v => ‖(1-retained (s a) δ)*y v‖^2)]
  apply (mul_le_mul_of_nonneg_left (D.law.mean_le
    (fun a => discard_energy (s a) hn hd hy.support)) (by positivity :
    0 ≤ 16*C^2*b/√(m:ℝ))).trans_eq
  push_cast
  field_simp
  rw [Real.sq_sqrt ht.le,mul_right_comm]

end Subthree.Frob.Residual.Retain
