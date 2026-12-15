import Subthree.CoarseStability

/-! Uniform conditional covariance of the original graph rows in column coordinates. -/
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

open Weighted

def graphVector (R : Run P) (j : Bool) (i : ℕ) :=
  Residual.raw (R.columnWeights j i) ((R.x i).entries j) ((R.x i).factor j)

theorem graph_moments (R : Run P) (j : Bool) :
    HasMoments R.rowWeights (R.graphVector j) := by
  intro k
  refine ⟨Weighted.momentBound (tailRate (s.price j) R.δ R.c)
    (2*Weighted.rowBudget (s.price j) R.δ) (2*k),?_⟩
  filter_upwards [R.matrix_input j] with i hi
  rw [← power_square,abs_of_nonneg (sq_nonneg _),power_square]
  exact higher_prior (raw_prior hi) _

theorem graph_uniform (R : Run P) (j : Bool) :
    Cells.Uniform ((R.graph_moments j).rows Bool) (R.cellRadius j) := by
  apply uniform_of_exponential (R.graph_moments j) (R.cellRate_pos j) (R.cellBound_pos j)
  intro T hp
  obtain ⟨D,hD⟩ := positive_density hp
  have hf : Tendsto (fun i => (R.x i).factor j) U atTop :=
    tendsto_atTop_mono' _ ((R.matrix_input j).mono fun i h => h.low)
      (tendsto_natCast_atTop_atTop.comp R.pwr_limit)
  obtain ⟨_,hu⟩ := (R.matrix_input j).exists
  have hb := Weighted.Pivot.uniform_abs hu.tests.const R.hc hu.tests.positive D
  filter_upwards [hf.eventually hb,R.matrix_input j,hD] with i hi hj hd
  apply hi hj hd (kernel_positive _)
  rw [graphVector,raw_gram _ _ (hj.power.trans_le hj.low).le,sub_self]
  exact Matrix.PosSemidef.zero

end Subthree.Run
