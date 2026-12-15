import Subthree.RunRecoverySum

/-! Refining the common partition forces the normalized count pairing with the mixed projection to vanish. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Residual Residual.Pivot Residual.Retain Tensor
open _root_.Matrix
variable {s : Setting} {P : Plan s} {R : Run P}
variable {i m : ℕ} {j : Bool} {b t ε : ℝ} {S : R.Scores} {C : ℕ → ℝ}
open Cells
variable {E F Z : Projector R.Row}
  {y : ∀ i, R.Row i → Vec (R.quadIndex i)}
open Localize (productRows product_kernel)
variable {T : Event R.Row}
variable {δ : ℝ} {L : ℕ → Level R.Row}


theorem ThreePieces.charge_small (h : R.ThreePieces E F Z) (j : Bool)
    (hy : Quad.Family R.rowWeights R.pwr y)
    (ha : AccurateGram R.rowWeights y (R.pieceVectors Z j) R.pwr δ L) (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ᶠ i in U, ∀ B : R.CellCharts Z j y δ (L l) i,
      ⟪encode (R.rowWeights i) (R.rowWeights i) (Tensor.kernel (R.pieceVectors E j i)),
        B.proj⟫ / (R.pwr i:ℝ) ≤ ε := by
  have hc := R.cellRadius_nn j
  have hd : 0 < ε/(1+R.cellRadius j) := by positivity
  filter_upwards [ha _ (pow_pos hd 2)] with l hl
  filter_upwards [hl,h.average_charge j hy δ (L l) hd] with i hi hs B
  rw [B.projection_charge]
  apply (hs B).trans
  apply (add_le_add_right
    (mul_le_mul_of_nonneg_left (delta_average (L l) B hd (hi B)) hc) _).trans_eq
  rw [← one_add_mul,mul_div_cancel₀ _ (by positivity)]

end Subthree.Run
