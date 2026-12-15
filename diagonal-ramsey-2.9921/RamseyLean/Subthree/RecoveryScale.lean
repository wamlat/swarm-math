import Subthree.RecoveryProducts

/-! Control the correction using the retained projection mass and normalize all three errors at the graph scale. -/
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

lemma divide_energy {u v w B H L X : ℝ} (hn : 1 ≤ n) (hb : 0 ≤ b)
    (hu : 0 ≤ u) (hu' : u ≤ B) (hv : v ≤ H) (hw : w ≤ L)
    (hx : X ≤ n^2 * (v + b*u)) :
    (2*n*u + 2*X + (n/2)^2*w)/n^2 ≤ (2+2*b)*B + 2*H + L/4 := by
  have hn' : 0 < n := by linarith
  rw [div_le_iff₀ (by positivity : 0 < n^2)]
  have le : n ≤ n^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_right le hu,hx,
    mul_le_mul_of_nonneg_left hu' (show 0 ≤ n^2 * (2+2*b) by positivity),
    mul_le_mul_of_nonneg_left hv (sq_nonneg n),mul_le_mul_of_nonneg_left hw (sq_nonneg n)]

lemma size_lower {m : ℕ} (hm : 0 < (m:ℝ)) : 1 ≤ (m:ℝ) := by
  have h : 0 < m := by exact_mod_cast hm
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h.ne'

end Subthree.Frob.Residual.Retain
