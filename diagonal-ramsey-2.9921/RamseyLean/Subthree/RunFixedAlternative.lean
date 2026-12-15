import Subthree.FixedFailure

/-! The reduction to a single fixed interval applies to every projected part of a graph run. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Band
open scoped Classical
variable (j : Bool)

theorem intermediate (E : Projector R.Row) :
    Intermediate R.rowWeights (R.pieceVectors E j) R.pwr := by
  intro ρ hp
  obtain ⟨t,δ,ht,hd,hh⟩ := R.piece_window j hp
  exact ⟨t,δ,ht,hd,hh.mono fun _ hi => hi E⟩

theorem fixed_alternative (E : Projector R.Row)
    (h : ¬ Compact R.rowWeights (R.pieceVectors E j) R.pwr) :
    Failure R.rowWeights (R.pieceVectors E j) R.pwr := by
  apply fixed_failure _ (R.intermediate j E) h
  exact R.pwr_limit.eventually (eventually_gt_atTop 0)

end Subthree.Run
