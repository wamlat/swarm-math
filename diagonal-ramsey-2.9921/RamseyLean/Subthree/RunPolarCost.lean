import Subthree.CoarseMeanPolar

/-! The action of the data on the true analysis matrix is asymptotically interchangeable with its polar action. -/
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
variable {k l : ℕ} {α : ℝ} {M : Level R.Row} (G : R.MixedHierarchy E Z j α M)

theorem MixedHierarchy.polar_small (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ᶠ i in U, ∀ B : G.Charts l i,
      B.polarLoss (R.normalized j i) (R.columnWeights j i) ≤ ε := by
  let c := 1 + (R.cellRadius j)^2
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [G.gram (ε^2/c) (by positivity)] with l hl
  have hd : (G.levels l).energy ((R.graph_moments j).rows Bool) < c :=
    lt_add_of_pos_of_le zero_lt_one ((G.levels l).energy_le (R.graph_uniform j))
  have ht := energy_limit ((R.graph_moments j).rows Bool) (G.levels l)
  filter_upwards [hl,R.matrix_input j,ht.eventually (gt_mem_nhds hd)] with i hi hu hx B
  apply B.polarLoss_bound _ _ _ ((lt_div_iff₀' hc).mp (hi B)).le he.le
  exact (scale_bound (finiteSplit R.rowWeights (G.levels l) i) (R.columnWeights j i)
    ((R.x i).entries j) hu.power hu.low).trans hx.le

end Subthree.Run
