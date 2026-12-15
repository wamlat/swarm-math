import Subthree.FlatSelection

/-! A single subspace sequence works at every fixed positive threshold for the graph remainder. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}

variable {E F Z : Projector R.Row}

open Residual Residual.Flat
open scoped Classical
namespace ThreePieces
variable (h : R.ThreePieces E F Z)
include h


theorem flat_selection (j : Bool) :
    Nonempty (Subspaces R.rowWeights (R.pieceVectors Z j) R.pwr) :=
  select_spaces fun _ he => h.flat_space j he he

end ThreePieces

end Subthree.Run
