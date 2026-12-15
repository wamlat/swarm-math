import Subthree.CoarseSteps

/-! Finite estimate for the error of radially bounded coefficients compared with the polar image of the data. -/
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

def fittedCoeff (C : ℝ) (a : A) (v : V) :=
  shrink C (U.packed B ρ a v) • U.packed B ρ a v

theorem fitted_error (ν : Weights V) (a : A)
    (hy : ∀ w, ‖y w‖^2 ≤ b*√(m:ℝ)) (hb : 0 ≤ b)
    (hs : ∀ w v, |B w v| ≤ C) (hc : 0 ≤ C)
    (ho : m * ν.mean (fun v => ((D.part a).mean fun w => B w v)^2) ≤ ε)
    (hx : m * ‖encode (D.part a) ν B * (encode (D.part a) ν B)ᵀ‖ ≤ t) :
    ν.mean (fun v => ‖U.fittedCoeff B ρ C a v - U.target B a v‖^2) ≤
      4 * ν.mean (fun v => ‖U.packed B ρ a v - U.packed B (D.part a) a v‖^2) +
      4 * ((1+b/δ)*ε) + 4 * (t * U.delta a) := by
  apply (mean_steps ν (U.packed B ρ a) (U.packed B (D.part a) a)
    (response (D.part a) (U.input a) B) (U.target B a)
    (fun v => U.target_bound B a v hs hc)).trans
  exact add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_left (U.center_cost B ν a hy hb ho) (by norm_num)) _)
    (mul_le_mul_of_nonneg_left (U.target_cost B ν a hx) (by norm_num))

end Coordinates

end Subthree.Frob.Residual.Retain
