import Subthree.RunColumnEstimate

/-! Sum with actual graph masses before the fine and coarse partition limits. -/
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

variable {D H : Level R.Row}
variable (h : H.Finer D) (B : R.CellCharts Z j y δ H i)

def coeffLoss := (finiteSplit R.rowWeights H i).law.mean (columnLoss h B)

theorem coeffLoss_bound (j : Bool) (Z : Projector R.Row) (hy : Quad.Family R.rowWeights R.pwr y)
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ i in U, ∀ B : R.CellCharts Z j y δ H i,
      coeffLoss h B ≤ 4 * packedError h B + ε +
        4 * ((1+R.cellRadius j) * (finiteSplit R.rowWeights H i).law.mean B.delta) := by
  have hr := (rare_limit H R.rowWeights).const_mul ((2/R.c+2/R.c)^2)
  rw [mul_zero] at hr
  filter_upwards [columnLoss_all h j Z hy hd (half_pos he),
    hr.eventually (gt_mem_nhds (half_pos he))] with i hi hs B
  apply ((finiteSplit R.rowWeights H i).law.mean_mono (fun a => hi a B)).trans
  simp only [Weights.mean_add,Weights.mean_const,Weights.mean_scale]
  change 4 * packedError h B + ε/2 + _ + _ ≤ _
  linarith only [hs]

end Subthree.Run
