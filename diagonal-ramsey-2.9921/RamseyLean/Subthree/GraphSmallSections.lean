import Subthree.NoMiddle

/-! For each graph remainder only the small-section obstruction remains. -/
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

theorem small_sections (j : Bool)
    (hc : ¬ Band.Compact R.rowWeights (R.pieceVectors Z j) R.pwr) :
    ∃ D, 1 ≤ D ∧ ∃ l B ξ : ℝ, 0 < l ∧ l < B ∧ 0 < ξ ∧
      SmallSections R.rowWeights (R.pieceVectors Z j)
        (fun i => (Band.fixed (R.rowWeights i) (R.pieceVectors Z j i) (R.pwr i) l B).z)
        R.pwr D ξ := by
  obtain ⟨D,hD,he⟩ := h.middle_cases j hc
  exact ⟨D,hD,he.resolve_left (no_middle R.pwr_limit
    ((R.piece_prior j).mono fun _ hi => (hi Z).2))⟩


end ThreePieces

end Subthree.Run
