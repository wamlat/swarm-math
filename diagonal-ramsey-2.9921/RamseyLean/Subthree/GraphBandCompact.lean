import Subthree.NoSmallSections

/-! Both graph remainders satisfy the spectral compactness estimate required for the higher moment argument. -/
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


open Residual.Localize

theorem band_compact (j : Bool) :
    Band.Compact R.rowWeights (R.pieceVectors Z j) R.pwr := by
  by_contra hc
  obtain ⟨D,hd,l,B,ξ,hl,hB,hξ,hs⟩ := h.small_sections j hc
  exact no_small_sections R.pwr_limit ((R.piece_prior j).mono fun _ hi => (hi Z).1)
    hd hξ hl hB hs

end ThreePieces

end Subthree.Run
