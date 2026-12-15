import Subthree.RunRecoveryLinear

/-! The count space is orthogonal to the square of any fixed regular array, including its restrictions. -/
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

theorem CountPiece.square_pairing (h : R.CountPiece E) (j : Bool)
    (hy : Quad.Family R.rowWeights R.pwr y) :
    Tendsto (fun i => ‖cross (R.rowWeights i) (R.pieceVectors E j i)
      (productRows (y i) (y i))‖^2) U (𝓝 0) := by
  obtain ⟨X,hx,he⟩ := hy.realize
  have ho := R.list_quad_orthogonal (h.member j)
  have hz := (Submodule.mem_orthogonal _ _).mp ho _ (Generator.pair_mem hx hx)
  rw [project_inner,project_ops (R.part E j).bounded] at hz
  have ht := image_inner (X.pair X) (R.part E j).rep
  rw [← RowOp.elem,hz] at ht
  apply ht.congr'
  filter_upwards with i
  change ⟪X.T i * (X.T i)ᵀ,(R.part E j).rep.val i⟫ = _
  rw [he,Quad.matrix,Quad.feature_kernel,← cross_kernel,real_inner_comm,
    ← R.kernel_encode _ i,R.piece_gram]
  have hp : Tensor.kernel (productRows (y i) (y i)) =
      fun v w => ⟪y i v,y i w⟫ * ⟪y i v,y i w⟫ := by
    funext v w
    exact product_kernel (y i) (y i) v w
  rw [hp]

end Subthree.Run
