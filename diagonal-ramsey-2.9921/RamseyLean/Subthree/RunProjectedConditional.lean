import Subthree.RunProjectedBound

/-! Every fixed finite real combination passes its square test almost surely under the conditional graph law. -/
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
variable {r : Recipes R F} {H : r.Index → d.Ω → ℝ}

variable {A : Type} [Fintype A]

theorem ThreePieces.conditional_sign (h : R.ThreePieces E F Z)
    (hr : Reads r.left r.right (d.sample E Z) H) (j : Bool) (c : A → ℝ) (s : A → r.Index) :
    ∀ᵐ u ∂d.ρ, 0 ≤ ∫ ω, d.quad j ω * linear c s H ω ^ 2 ∂d.law E Z u := by
  have hm : Measurable (fun ω => d.quad j ω * linear c s H ω ^ 2) :=
    (d.quad_meas j).mul ((linear_meas (fun k => (hr.2 k).1) c s).pow_const _)
  have ha := r.admissible c s
  refine rect_nonneg d.nested hr.1 hm ?_ (ha.test_bound F j) (h.projected_rectangle j ha)
  have hs := ae_all_iff.mpr fun a => (hr.2 (s a)).2
  filter_upwards [hs,((h.quadratics d).2 j).2] with x hx hq
  exact hq.mul ((tendsto_finsetSum univ fun a _ => (hx a).const_mul (c a)).pow 2)

end Subthree.Run
