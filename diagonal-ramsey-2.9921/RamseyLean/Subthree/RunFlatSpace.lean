import Subthree.FlatSpace

/-! Apply the uniform list orthogonality of the remainder to obtain the flat subspace at any threshold and loss. -/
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


lemma quiet (j : Bool) (k : ℕ) (B : ℝ) {δ : ℝ} (hd : 0 < δ) :
    ∀ᶠ i in U, Quiet (R.rowWeights i) (R.pieceVectors Z j i) (R.pwr i) k B δ := by
  filter_upwards [(h.remainder j).1 k k B B hd] with i hi J _ _ f hf
  rw [R.piece_gram]
  exact (le_abs_self _).trans (hi f f hf hf)

theorem flat_space (j : Bool) {ε δ : ℝ} (he : 0 < ε) (hd : 0 < δ) :
    ∀ᶠ i in U, ∃ P, Good (R.rowWeights i) (R.pieceVectors Z j i) (R.pwr i) ε δ P := by
  obtain ⟨k,B,hc⟩ := constants ε ((2/R.c)^2) (Weighted.cost (s.price j) R.δ R.c)
    (projRate (s.price j) R.δ R.c)
  filter_upwards [R.piece_prior j,h.quiet j k B (show 0 < δ*ε^4 by positivity)] with i hp hq
  exact good_space (scarce he (hp Z).1 (hp Z).2 hc hq)

end ThreePieces

end Subthree.Run
