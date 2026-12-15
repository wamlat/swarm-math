import Subthree.RunColumnPositive

/-! Use the bounded-column estimate to cover the fine cells of limiting mass zero. -/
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

theorem columnLoss_all (j : Bool) (Z : Projector R.Row) (hy : Quad.Family R.rowWeights R.pwr y)
    (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ i in U, ∀ a : H.Label, ∀ B : R.CellCharts Z j y δ H i,
      columnLoss h B a ≤ 4 * stepLoss h B a + ε + 4 * ((1+R.cellRadius j) * B.delta a) +
        (2/R.c+2/R.c)^2 * rare R.rowWeights H a := by
  rw [eventually_all]
  intro a
  by_cases hp : 0 < prob R.rowWeights (H.event a)
  · filter_upwards [columnLoss_positive h j Z hy hd a hp he] with i hi B
    rw [rare,Sampling.hit_zero (not_not.mpr hp),mul_zero,add_zero]
    exact hi B
  filter_upwards [R.normalized_bound j] with i hi B
  rw [rare,Sampling.hit_one hp,mul_one]
  have h₁ := R.cellRadius_nn j
  have h₂ := B.delta_nonneg a
  have h₃ : 0 ≤ stepLoss h B a := Weights.mean_nonneg _ fun _ => sq_nonneg _
  exact (columnLoss_le h B hi a).trans (le_add_of_nonneg_left (by positivity))

end Subthree.Run
