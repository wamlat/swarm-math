import Subthree.LoebSquareBlocks

/-! Regular comparison on the conditional graph sample from finite-block tests, Gaussianity and signed approximation alone. -/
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

theorem ThreePieces.regular_blocks (h : R.ThreePieces E F Z) (hd : d.prepared Z)
    (l : Marks d) {J : Type} {H : J → d.Ω → ℝ}
    (hb : ∀ᵐ u ∂d.ρ, BlockLimits (d.law E Z u) d.gauss d.quad H) :
    (∀ᵐ u ∂d.ρ, Nonempty (Marginal.Laws l.model (d.law E Z u))) ∧
    (∀ᵐ u ∂d.ρ, 0 ≤ d.cov E Z u →
      Compare.Associated ((d.law E Z u).map (Compare.pair l.model))) := by
  apply h.regular_comparison hd l
  filter_upwards [hb,h.regular_lp d,h.conditional_means d] with u hu hi hm
  exact hu.approx (fun j => (hi j).2) (fun j => (hm j).2.1)

end Subthree.Run
