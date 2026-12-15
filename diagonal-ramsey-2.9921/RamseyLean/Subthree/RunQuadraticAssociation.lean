import Subthree.LoebQuadraticAssociation

/-! For the prepared graph sample, the Gaussian quadratic representation suffices for association of the regular pair. -/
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

theorem ThreePieces.association (h : R.ThreePieces E F Z) (hd : d.prepared Z)
    (l : Marks d)
    (hq : ∀ᵐ u ∂d.ρ, QuadraticLimit (d.law E Z u) d.gauss d.quadraticPair) :
    ∀ᵐ u ∂d.ρ, 0 ≤ d.cov E Z u →
      Compare.Associated ((d.law E Z u).map (Compare.pair l.model)) :=
  h.association_of_quadratics hd l square_correlation hq

end Subthree.Run
