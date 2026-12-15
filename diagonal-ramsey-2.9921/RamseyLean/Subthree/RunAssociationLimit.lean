import Subthree.LoebLowerConvergence

/-! Fibrewise lower ray tests on approximating quadratic pairs suffice for the association field. -/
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

theorem ThreePieces.association_limit (h : R.ThreePieces E F Z) (hd : d.prepared Z)
    (l : Marks d)
    (hi : ∀ᵐ u ∂d.ρ, IndepFun d.gaussianPair d.quadraticPair (d.law E Z u))
    (hq : ∀ᵐ u ∂d.ρ, ApproxLower (d.law E Z u) (d.quad true) (d.quad false)) :
    ∀ᵐ u ∂d.ρ, 0 ≤ d.cov E Z u →
      Compare.Associated ((d.law E Z u).map (Compare.pair l.model)) :=
  h.regular_associated hd l hi (hq.mono fun _ hu =>
    hu.associated (d.quad_meas true) (d.quad_meas false))

end Subthree.Run
