import Subthree.SectionAlternative

/-! A noncompact graph remainder forces a sequence of small sections or a fitted family with negligible upper spectrum. -/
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

theorem tail_cases (j : Bool)
    (hc : ¬ Band.Compact R.rowWeights (R.pieceVectors Z j) R.pwr) :
    ∃ D, 1 ≤ D ∧
      (HasFits R.rowWeights (R.pieceVectors Z j) (fun i => R.Row i × R.Row i) R.pwr D ∨
        ∃ l B ξ : ℝ, 0 < l ∧ l < B ∧ 0 < ξ ∧
          SmallSections R.rowWeights (R.pieceVectors Z j)
            (fun i => (Band.fixed (R.rowWeights i) (R.pieceVectors Z j i) (R.pwr i) l B).z)
            R.pwr D ξ) := by
  obtain ⟨S,l,B,ξ,hl,hB,hξ,hx⟩ := h.third_input j hc
  obtain ⟨D,hD,hc'⟩ := section_alternative S R.pwr_limit hξ (hx.mono fun _ hi => hi.2)
  exact ⟨D,hD,hc'.imp_right fun hu => ⟨l,B,ξ,hl,hB,hξ,hu⟩⟩


end ThreePieces

end Subthree.Run
