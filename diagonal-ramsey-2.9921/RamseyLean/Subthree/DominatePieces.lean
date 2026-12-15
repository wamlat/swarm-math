import Subthree.GraphProjections

/-! Every projected piece is dominated by the rectangular graph operator. The positive extension theorem applies to all regular arrays on the common slots. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

open Quad

theorem part_dominated (E : Projector R.Row) (j : Bool) :
    (R.part E j).Dominated (R.matrixFactor j) := by
  filter_upwards [R.overlap_dominated j] with i hi
  have hu := hi.add (R.part_positive E.complement j i)
  unfold part at hu ⊢
  rw [RowOp.Positive.complement_matrix,sub_add_sub_cancel] at hu
  exact hu

theorem part_encode (D : RowOp R.Row R.pwr) (i : ℕ) :
    D.T i = (R.pwr i : ℝ) • encode (R.rowWeights i) (R.rowWeights i) (R.kernel D i) := by
  rw [R.kernel_encode]
  exact (smul_inv_smul₀ (by exact (R.x i).npos.ne' : (R.pwr i:ℝ) ≠ 0) _).symm

theorem regular_kill (j : Bool) {D : RowOp R.Row R.pwr}
    (hd : D.Positive) (hb : D.Dominated (R.matrixFactor j))
    (ho : D.elem ∈ (Generator.generated R.quadRows)ᗮ)
    {X : Seq (Mats R.Row (IJ R.quadIndex))}
    {x : ∀ i, R.Row i → Tensor.Vec (R.quadIndex i)} {A B : ℝ} {k : ℕ}
    (hx : ∀ᶠ i in U, X.val i = features (R.rowWeights i) (x i) (x i))
    (ha : 1 ≤ A) (hb' : 0 ≤ B)
    (h : ∀ᶠ i in U, Fit (R.rowWeights i) (x i) (R.pwr i) A B ∧ Occupies (x i) (R.pwr i) k) :
    D.act (IJ R.quadIndex) (image X) = 0 := by
  apply RowOp.extend hd ho hb (R.quad_transport j)
  apply (R.to_columns j).regular R.pwr_limit _ hx ha hb' h
  exact Eventually.of_forall fun i =>
    transpose_encode R.rowWeights (R.columnWeights j) (fun i => (R.x i).entries j) i

end Subthree.Run
