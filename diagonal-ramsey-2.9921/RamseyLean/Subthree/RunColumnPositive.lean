import Subthree.RunCoarseColumns

/-! The sharp estimate for a fixed fine cell with positive limiting mass. -/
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

theorem columnLoss_positive (j : Bool) (Z : Projector R.Row) (hy : Quad.Family R.rowWeights R.pwr y)
    (hd : 0 < δ) (a : H.Label) (hp : 0 < prob R.rowWeights (H.event a)) (he : 0 < ε) :
    ∀ᶠ i in U, ∀ B : R.CellCharts Z j y δ H i,
      columnLoss h B a ≤ 4 * stepLoss h B a + ε + 4 * ((1+R.cellRadius j) * B.delta a) := by
  obtain ⟨_,b,hb⟩ := hy
  have hc := R.hc
  have hb' : 0 ≤ b := zero_le_one.trans hb.exists.choose_spec.one
  have ht : 0 < ε/4/(1+b/δ) := by positivity
  filter_upwards [(graph_offset j hp).eventually (gt_mem_nhds ht),graph_cov j hp,hb,
    R.normalized_bound j] with i hi hg hu hs B
  have hf := B.fitted_error (R.normalized j i)
    ((finiteSplit R.rowWeights D i).part (parent h a)) (R.columnWeights j i)
    a hu.length hb' hs (by positivity) hi.le hg
  rw [mul_div_cancel₀ _ (show 1+b/δ ≠ 0 by positivity),
    mul_div_cancel₀ _ (by norm_num : (4:ℝ) ≠ 0)] at hf
  unfold columnLoss coeffColumn
  rw [coeffRadius,ite_eq_left (parent_positive h a hp)]
  exact hf

end Subthree.Run
