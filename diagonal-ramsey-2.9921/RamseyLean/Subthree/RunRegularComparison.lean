import Subthree.RunRegularSpectra

/-! A common sequence of positive square approximations provides both regular-law obligations on the original graph sample. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} {R : Run P}
open MeasureTheory Cells Loeb
open Tensor.Rooted
open scoped ENNReal Classical
attribute [local instance] row_exists
variable {G : Bool → R.Scores} {m : Ramsey.Mode} {i n : ℕ} {M : ℝ}
  {p : ℕ → Level R.Row} {L : Level R.Row}
open Approximation
variable {E F Z : Projector R.Row}
open ProbabilityTheory Compare
variable {d : JointSample R}

theorem ThreePieces.regular_comparison (h : R.ThreePieces E F Z) (hd : d.prepared Z)
    (l : Marks d) (hq : ∀ᵐ u ∂d.ρ, QuadraticApprox (d.law E Z u) d.gauss d.quad) :
    (∀ᵐ u ∂d.ρ, Nonempty (Marginal.Laws l.model (d.law E Z u))) ∧
    (∀ᵐ u ∂d.ρ, 0 ≤ d.cov E Z u →
      Compare.Associated ((d.law E Z u).map (Compare.pair l.model))) := by
  refine ⟨h.regular_spectra l hq,h.association hd l ?_⟩
  filter_upwards [hq,h.regular_lp d] with u hu hi
  exact hu.limit fun j => (hi j).2

end Subthree.Run
