import Subthree.CoarseCellAction

/-! The common projection of the graph matrix and the polynomial of degree one differ by a small Frobenius error whenever the scaled pair norms are bounded. -/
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

def evaluate (X : A → V → Vec (Feature I J)) (w : W) (v : V) :=
  ⟪U.input (D.tag w) w,X (D.tag w) v⟫

lemma first_order (ν : Weights V) (X : A → V → Vec (Feature I J))
    (hc : ∀ a, (m:ℝ) * pairingNorm ν (X a) ≤ C) :
    ‖encode μ ν (U.evaluate X) - U.proj * encode μ ν B‖^2 ≤
      2 * (D.law.mean U.delta * C) +
      2 * D.law.mean (fun a => ν.mean fun v => ‖X a v - U.target B a v‖^2) := by
  have he := D.projection_error U.factors ν B (fun a w v => ⟪U.input a w,X a v⟫)
  unfold proj evaluate
  rw [he,← Weights.mean_right,← Weights.mean_scale,← Weights.mean_scale,← Weights.mean_add]
  apply D.law.mean_mono
  intro a
  exact (U.cell_action B ν a (X a)).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hc a) (U.delta_nonneg a))
      (by norm_num)) _)

end Coordinates

end Subthree.Frob.Residual.Retain
