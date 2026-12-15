import Subthree.CoarseRescale

/-! The target coefficient of each column is the image of its weighted entries under the polar factor. -/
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

def target (a : A) (v : V) :=
  (unitPart (U.factors a))ᵀ * column (D.part a) B v

omit [Fintype V] in
lemma target_bound (a : A) (v : V) (hb : ∀ w v, |B w v| ≤ C) (hc : 0 ≤ C) :
    ‖U.target B a v‖ ≤ C := by
  apply (Op.transpose (unit_op _) zero_le_one _).trans
  rw [one_mul]
  apply le_of_sq_le_sq _ hc
  rw [Pivot.column_sq]
  exact (D.part a).mean_le fun w => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hb w v) 2

lemma target_cost (ν : Weights V) (a : A)
    (hx : m * ‖encode (D.part a) ν B * (encode (D.part a) ν B)ᵀ‖ ≤ C) :
    ν.mean (fun v => ‖response (D.part a) (U.input a) B v - U.target B a v‖^2) ≤
      C * U.delta a := by
  simp only [column_response,target,← Matrix.sub_mul,← transpose_sub]
  rw [column_error]
  apply (left_polar (U.factors a) (U.fixes a) _).trans
  rw [mul_comm C,mul_comm (U.delta a),delta]
  unfold gap
  rw [← analysis_right]
  exact (mul_le_mul_of_nonneg_right hx (by positivity : 0 ≤ ‖_‖ / (m:ℝ))).trans' (by
    have hm := U.size
    field_simp
    exact le_rfl)

end Coordinates

end Subthree.Frob.Residual.Retain
