import Subthree.RunRecoveryCell

/-! Sum over a finite partition and let the total weight of null labels tend to zero. -/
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


theorem ThreePieces.average_charge (h : R.ThreePieces E F Z) (j : Bool)
    (hy : Quad.Family R.rowWeights R.pwr y) (δ : ℝ) (M : Level R.Row) (he : 0 < ε) :
    ∀ᶠ i in U, ∀ B : R.CellCharts Z j y δ M i,
      (finiteSplit R.rowWeights M i).law.mean (B.charge (R.pieceVectors E j i)) ≤
        ε + R.cellRadius j * (finiteSplit R.rowWeights M i).law.mean B.delta := by
  have hr := (rare_limit M R.rowWeights).const_mul ((2/R.c)^2)
  rw [mul_zero] at hr
  filter_upwards [h.cell_charge j hy δ M (half_pos he),
    hr.eventually (gt_mem_nhds (half_pos he))] with i hi ht B
  apply ((finiteSplit R.rowWeights M i).law.mean_mono (fun a => hi a B)).trans
  rw [Weights.mean_add,Weights.mean_add,Weights.mean_const,Weights.mean_scale,
    Weights.mean_scale]
  linarith only [ht]

lemma delta_average (M : Level R.Row) (B : R.CellCharts Z j y δ M i)
    (he : 0 < ε) (hb : deltaLoss M B < ε^2) :
    (finiteSplit R.rowWeights M i).law.mean B.delta ≤ ε :=
  le_of_sq_le_sq ((Mixed.sq_mean _ _).trans hb.le) he.le

end Subthree.Run
