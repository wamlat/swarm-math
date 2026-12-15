import Subthree.ThirdMomentInput

/-! A noncompact graph remainder gives a flat sequence and a single fixed band with persistent third moment. -/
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


theorem third_input (j : Bool)
    (hc : ¬ Band.Compact R.rowWeights (R.pieceVectors Z j) R.pwr) :
    ∃ (S : Subspaces R.rowWeights (R.pieceVectors Z j) R.pwr) (l B ξ : ℝ),
      0 < l ∧ l < B ∧ 0 < ξ ∧ ∀ᶠ i in U,
        Good (R.rowWeights i) (R.pieceVectors Z j i) (R.pwr i) (S.level i) (S.level i) (S.proj i) ∧
        ThirdInput (R.rowWeights i) (R.pieceVectors Z j i)
          (Band.fixed (R.rowWeights i) (R.pieceVectors Z j i) (R.pwr i) l B).z
          (R.pwr i) ((2/R.c)^2) (Weighted.cost (s.price j) R.δ R.c)
          (tailRate (s.price j) R.δ R.c) (2*Weighted.rowBudget (s.price j) R.δ)
          (projRate (s.price j) R.δ R.c) B
          (Weighted.momentBound (tailRate (s.price j) R.δ R.c)
            (2*Weighted.rowBudget (s.price j) R.δ) 4 / l) ξ := by
  obtain ⟨S⟩ := h.flat_selection j
  obtain ⟨l,B,ξ,hl,hB,hξ,hf⟩ := R.fixed_alternative j Z hc
  refine ⟨S,l,B,ξ,hl,hB,hξ,?_⟩
  filter_upwards [S.good,hf,R.piece_prior j] with i hi hu hp
  exact ⟨hi,Band.fixed_input (hp Z).1 (hp Z).2 hl hB hu⟩

end ThreePieces

end Subthree.Run
