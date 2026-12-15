import Subthree.WickGrowth

/-! Both Gaussian remainders have the required square-root growth of limiting Gram norms. -/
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


open Cells Tensor

theorem gram_growth (j : Bool) :
    Growth R.rowWeights (R.pieceVectors Z j) 1 := by
  let P₀ : Level R.Row := { Label := Unit, tag := fun _ _ => () }
  obtain ⟨p,_,hg⟩ := h.gaussian_partitions P₀
  exact Wick.growth (h.regime j).diffuse (hg j) (R.cell_uniform j Z)


end ThreePieces

end Subthree.Run
