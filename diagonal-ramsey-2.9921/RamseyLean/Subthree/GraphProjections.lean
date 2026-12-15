import Subthree.RunMovement

/-! A common three-way split for the two actual graph overlaps. The transport hypotheses are all discharged. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

theorem quad_transport : R.QuadTransport := by
  intro j
  constructor
  · apply (R.to_columns j).carries R.pwr_limit
    exact Eventually.of_forall fun i => Quad.transpose_encode R.rowWeights
      (R.columnWeights j) (fun i => (R.x i).entries j) i
  exact (R.to_rows j).carries R.pwr_limit (Eventually.of_forall fun i => rfl)

theorem three_pieces : ∃ E F Z : Projector R.Row, R.ThreePieces E F Z :=
  R.split_of_transport R.quad_transport

end Subthree.Run
