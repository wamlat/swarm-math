import Subthree.CoarsePolar

/-! The constant and the centering correction have a common small cost on a positive fine cell. -/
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

omit [Fintype V] in
lemma packed_response (a : A) (v : V) :
    response (D.part a) (U.input a) B v - U.packed B (D.part a) a v =
      (D.part a).mean (fun w => B w v) • centering J (U.p a) := by
  unfold input packed linCoeff quadCoeff
  rw [feature_response,add_sub_cancel_left]

lemma center_cost (ν : Weights V) (a : A) (hy : ∀ w, ‖y w‖^2 ≤ b*√(m:ℝ))
    (hb : 0 ≤ b)
    (hx : m * ν.mean (fun v => ((D.part a).mean fun w => B w v)^2) ≤ ε) :
    ν.mean (fun v => ‖U.packed B (D.part a) a v - response (D.part a) (U.input a) B v‖^2)
      ≤ (1+b/δ)*ε := by
  have hp : ‖U.p a‖^2 ≤ b/δ * (m:ℝ) := by
    have h := retained_mass (U.quad a) (Real.sqrt_pos.mpr U.size) U.threshold hy
    rwa [Real.sq_sqrt U.size.le] at h
  have hu : 1+‖U.p a‖^2/2 ≤ (1+b/δ)*(m:ℝ) := by
    linarith only [hp,size_lower U.size,sq_nonneg ‖U.p a‖]
  simp only [norm_sub_rev (U.packed B (D.part a) a _),packed_response,norm_smul,mul_pow,
    Real.norm_eq_abs,sq_abs,centering_sq,Weights.mean_right]
  rw [mul_comm]
  apply (mul_le_mul_of_nonneg_right hu (ν.mean_nonneg fun _ => sq_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hx (add_nonneg zero_le_one (div_nonneg hb U.threshold.le))

end Coordinates

end Subthree.Frob.Residual.Retain
