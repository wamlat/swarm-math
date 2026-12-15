import Subthree.RecoveryRectangle

/-! The count and remainder components have vanishing conditional linear pairing on every fixed positive cell. -/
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

theorem ThreePieces.linear_pairing (h : R.ThreePieces E F Z) (j : Bool)
    (hp : 0 < prob R.rowWeights T) :
    Tendsto (fun i => ‖cross (condition R.rowWeights T i) (R.pieceVectors E j i)
      (R.pieceVectors Z j i)‖^2) U (𝓝 0) := by
  classical
  apply conditional_cross hp
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε he
  filter_upwards [(h.rectangles j j).2.1 (ε/2) (half_pos he)] with i hi
  rw [masked_rectangle,Real.norm_eq_abs]
  have ht := hi (T i).toFinset (T i).toFinset
  rw [← R.piece_gram E j,← R.piece_gram Z j] at ht
  exact ht.trans_lt (half_lt_self he)

end Subthree.Run
