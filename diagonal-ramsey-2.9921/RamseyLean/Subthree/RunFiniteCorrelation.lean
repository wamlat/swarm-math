import Subthree.LoebSquareComparison

/-! Association on the graph sample from a Gaussian quadratic representation and finite correlation. -/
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

theorem ThreePieces.association_of_quadratics (h : R.ThreePieces E F Z) (hd : d.prepared Z)
    (l : Marks d) (hc : SquareCorrelation)
    (hq : ∀ᵐ u ∂d.ρ, QuadraticLimit (d.law E Z u) d.gauss d.quadraticPair) :
    ∀ᵐ u ∂d.ρ, 0 ≤ d.cov E Z u →
      Compare.Associated ((d.law E Z u).map (Compare.pair l.model)) :=
  h.association_limit hd l (hq.mono fun _ hu => hu.independent d.gauss_meas d.q_meas)
    (hq.mono fun _ hu => hu.approx hc)

end Subthree.Run
