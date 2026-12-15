import Subthree.RunRegularRealization

/-! After the regular realization the remaining data consist of the marked approximation and the law and convergence of the compensated counts. -/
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

structure Marks.Process (l : Marks d) (E Z : Projector R.Row) : Prop where
  tests : Nonempty (R.MarkedLimits (R.regularScore E) d.C d.ρ (d.law E Z)
    l.model l.Λ l.w l.W)
  noise : ∀ᵐ u ∂d.ρ, ∃ B : ℕ → Poisson.Window d.Ω l.Y,
    (∀ n, (B n).intensity = (l.Λ u).restrict (l.W n)) ∧
    (∀ n k ω, (l.w k n ω).Perm (((B n).points ω).tuples k)) ∧
    (∀ n, Poisson.Local (B n) l.model) ∧
    (∀ n, Poisson.Free (B n) (d.law E Z u) l.model) ∧
    Poisson.Exhausts B l.model (d.law E Z u)

theorem ThreePieces.complete_of_process (h : R.ThreePieces E F Z) (hd : d.prepared Z)
    (hp : r.prepared Z d.levels) (hv : r.visible d.levels)
    (hr : Reads r.left r.right (d.sample E Z) H) {l : Marks d} (hl : l.Process E Z) :
    l.Complete E Z := by
  obtain ⟨hs,ha⟩ := h.regular_fields hd hp hv hr l
  exact ⟨hl.tests,hs,ha,hl.noise⟩

end Subthree.Run
