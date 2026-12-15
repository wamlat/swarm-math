import Subthree.MiddleAlternative

/-! Any noncompact graph remainder forces small sections or a uniform middle spectral obstruction. -/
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

theorem polar_tests (j : Bool) : PolarTests R.rowWeights (R.pieceVectors Z j) R.pwr :=
  fun _ _ _ _ hc hb hd he q => h.polar j hc hb hd he q

theorem middle_cases (j : Bool)
    (hc : ¬ Band.Compact R.rowWeights (R.pieceVectors Z j) R.pwr) :
    ∃ D, 1 ≤ D ∧
      (HasMiddle R.rowWeights (R.pieceVectors Z j) (fun i => R.Row i × R.Row i) R.pwr D ∨
        ∃ l B ξ : ℝ, 0 < l ∧ l < B ∧ 0 < ξ ∧
          SmallSections R.rowWeights (R.pieceVectors Z j)
            (fun i => (Band.fixed (R.rowWeights i) (R.pieceVectors Z j i) (R.pwr i) l B).z)
            R.pwr D ξ) := by
  obtain ⟨D,hD,hh⟩ := h.tail_cases j hc
  exact ⟨D,hD,hh.imp_left fun hf => hf.middle (zero_lt_one.trans_le hD) R.pwr_limit
    ((R.piece_prior j).mono fun _ hi => (hi Z).1) (h.polar_tests j)⟩


end ThreePieces

end Subthree.Run
