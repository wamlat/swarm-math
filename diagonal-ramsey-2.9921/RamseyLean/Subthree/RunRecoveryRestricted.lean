import Subthree.RunRecoverySquares

/-! Inserting a cell mask in the regular vectors implements conditioning in the square test. -/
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

theorem CountPiece.conditional_square (h : R.CountPiece E) (j : Bool)
    (hy : Quad.Family R.rowWeights R.pwr y) (hp : 0 < prob R.rowWeights T) :
    Tendsto (fun i => ‖cross (condition R.rowWeights T i) (R.pieceVectors E j i)
      (productRows (y i) (y i))‖^2) U (𝓝 0) := by
  apply conditional_cross hp
  have hm := hy.mask (mark T) fun i w => by
    rw [abs_of_nonneg (mark_nn _ i w)]
    exact mark_le _ _ _
  apply (h.square_pairing j hm).congr'
  filter_upwards with i
  have he : productRows (fun w => mark T i w • y i w) (fun w => mark T i w • y i w) =
      fun w => mark T i w • productRows (y i) (y i) w := by
    funext w
    by_cases hw : w ∈ T i
    · simp only [productRows,mark,ite_eq_left hw,one_smul]
    simp [productRows,mark,hw,Localize.prodVec,box,Tensor.vec]
    rfl
  rw [he]

end Subthree.Run
