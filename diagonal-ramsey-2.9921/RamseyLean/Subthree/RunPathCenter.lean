import Subthree.PointWindowTests

/-! All deleted scores are centred under the actual joint graph law, for every measurable choice of mark jumps. -/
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
open Frob.Prefix
variable {b : Bool → Space → ℝ}

theorem ThreePieces.total_center (h : R.ThreePieces E F Z) (d : JointSample R)
    (hb : ∀ j, Measurable (b j)) (j : Bool) :
    ∀ᵐ u ∂d.ρ, Integrable ((d.model hb).totalScore j) (d.law E Z u) ∧
      (∫ ω, (d.model hb).totalScore j ω ∂d.law E Z u) = 0 := by
  have he : (d.model hb).totalScore j =
      fun ω => d.quad j ω + d.gauss j ω + d.countPart j ω := by
    funext ω
    change ω.1.2.2 j + d.countPart j ω =
      ω.1.2.2 j - d.gauss j ω + d.gauss j ω + d.countPart j ω
    rw [sub_add_cancel]
  rw [he]
  filter_upwards [(d.counts E Z).mean_zero d.nested j (R.part_diffuse E j),
    (h.quadratics d).mean_zero d.nested j (R.part_diffuse F j),
    (d.grams E Z).mean_zero d.nested j (R.part_diffuse Z j)] with u ha hb hc
  refine ⟨(hb.1.add hc.1).add ha.1,?_⟩
  change (∫ ω, (d.quad j + d.gauss j) ω + d.countPart j ω ∂Loeb.kernel R.rowWeights d.levels
    (d.sample E Z) u) = 0
  rw [integral_add (hb.1.add hc.1) ha.1,integral_add' hb.1 hc.1,hb.2,hc.2,ha.2,add_zero,add_zero]

theorem ThreePieces.ordered_center (h : R.ThreePieces E F Z) (d : JointSample R)
    (hb : ∀ j, Measurable (b j)) (j : Bool) (t : ℝ) :
    ∀ᵐ u ∂d.ρ, Prefix.Centered (d.law E Z u) (d.model hb) j t := by
  filter_upwards [h.total_center d hb j,h.total_center d hb (!j)] with u hx hy
  have hi := hy.1.const_mul t
  refine ⟨hx.1.add hi,?_⟩
  change (∫ ω, (d.model hb).totalScore j ω + t * (d.model hb).totalScore (!j) ω
    ∂d.law E Z u) = 0
  rw [integral_add hx.1 hi,integral_const_mul,hx.2,hy.2,mul_zero,add_zero]

end Subthree.Run
