import Subthree.ThirdVanish

/-! Apply the third moment result to both graph remainders with the original distribution on rows. -/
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


open Residual.Retain Tensor

theorem regime (j : Bool) :
    Regime R.rowWeights (R.pieceVectors Z j) R.pwr
      ((2/R.c)^2) (Weighted.cost (s.price j) R.δ R.c)
      (tailRate (s.price j) R.δ R.c) (2*Weighted.rowBudget (s.price j) R.δ) :=
  ⟨R.pwr_limit,pow_pos (div_pos (by norm_num) R.hc) _,
    (R.piece_prior j).mono fun _ hi => (hi Z).1,h.band_compact j⟩

theorem third_vanish (j : Bool) :
    NoPrimitive R.rowWeights (R.pieceVectors Z j) 3 :=
  (h.regime j).third

end ThreePieces

end Subthree.Run
