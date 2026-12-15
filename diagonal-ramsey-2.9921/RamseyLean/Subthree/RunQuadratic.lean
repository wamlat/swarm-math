import Subthree.CrossTrace

/-! Orthogonality of the two actual row spaces and the precise transport condition needed for a joint split. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

abbrev quadIndex := Quad.Index R.pwr
def quadRows := Quad.family R.rowWeights R.quadIndex R.pwr
def quadColumns (j : Bool) := Quad.family (R.columnWeights j) R.quadIndex R.pwr

theorem quad_admissible : Generator.Admissible R.quadRows :=
  Quad.square_admissible R.pwr_limit

theorem quad_col_admissible (j : Bool) : Generator.Admissible (R.quadColumns j) :=
  Quad.square_admissible R.pwr_limit

theorem list_quad_orthogonal :
    Generator.generated R.listRows ≤ (Generator.generated R.quadRows)ᗮ := by
  intro x hx
  rw [Submodule.mem_orthogonal]
  intro y hy
  exact (Submodule.mem_orthogonal' _ _).mp
    (Quad.spaces (I := R.quadIndex) (J := R.slotIndex) R.pwr_limit hy) _ hx

def QuadTransport := ∀ j, (R.matrixFactor j).Transport (Support.span R.quadRows)
  (Support.span (R.quadColumns j))

def ThreePieces (E F Z : Projector R.Row) :=
  R.CountPiece E ∧ ∀ j, Generator.Decomposition R.listRows R.quadRows
    (R.overlap j) (R.overlap_positive j) E F Z

theorem split_of_transport (ht : R.QuadTransport) :
    ∃ E F Z : Projector R.Row, R.ThreePieces E F Z :=
  R.joint_parts R.quad_admissible R.list_quad_orthogonal (fun j => (R.scaling j).preserves (ht j))

end Subthree.Run
