import Subthree.RunRegularPair

/-! Association of the regular pair follows from independence and association of the quadratic pair on each fibre. -/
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

theorem ThreePieces.gauss_associated (h : R.ThreePieces E F Z) (hd : d.prepared Z) :
    ∀ᵐ u ∂d.ρ, 0 ≤ d.cov E Z u →
      Compare.Associated ((d.law E Z u).map d.gaussianPair) := by
  filter_upwards [h.gaussian_moments hd] with u hu
  exact hu.associated true false (d.gauss_meas true) (d.gauss_meas false)

theorem ThreePieces.regular_associated (h : R.ThreePieces E F Z) (hd : d.prepared Z)
    (l : Marks d)
    (hi : ∀ᵐ u ∂d.ρ, IndepFun d.gaussianPair d.quadraticPair (d.law E Z u))
    (hq : ∀ᵐ u ∂d.ρ, Compare.Associated ((d.law E Z u).map d.quadraticPair)) :
    ∀ᵐ u ∂d.ρ, 0 ≤ d.cov E Z u →
      Compare.Associated ((d.law E Z u).map (Compare.pair l.model)) := by
  filter_upwards [h.gauss_associated hd,hi,hq] with u hg hi' hq' hc
  rw [l.regular_split]
  exact associated_indep d.g_meas d.q_meas hi' (hg hc) hq'

end Subthree.Run
