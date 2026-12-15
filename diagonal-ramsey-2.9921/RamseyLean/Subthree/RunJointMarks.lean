import Subthree.RunJointFields

/-! Mark coordinates and the remaining distributional assertions on the common graph sample. -/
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
open Compare
variable {d : JointSample R}

structure Marks (d : JointSample R) where
  Y : Type
  [ys : MeasurableSpace Y]
  jump : Bool → Y → ℝ
  meas : ∀ j, Measurable (jump j)
  off : s.u = 0 → ∀ y, jump false y = 0
  Λ : d.X → Measure Y
  sig : ∀ u, SigmaFinite (Λ u)
  w : Ramsey.Model.Lists d.Ω Y
  W : ℕ → Set Y

attribute [instance] Marks.ys

abbrev Marks.model (l : Marks d) := d.model l.meas

structure Marks.Complete (l : Marks d) (E Z : Projector R.Row) : Prop where
  tests : Nonempty (R.MarkedLimits (R.regularScore E) d.C d.ρ (d.law E Z)
    l.model l.Λ l.w l.W)
  spectra : ∀ᵐ u ∂d.ρ, Nonempty (Marginal.Laws l.model (d.law E Z u))
  association : ∀ᵐ u ∂d.ρ, 0 ≤ d.cov E Z u →
    Associated ((d.law E Z u).map (Compare.pair l.model))
  noise : ∀ᵐ u ∂d.ρ, ∃ B : ℕ → Poisson.Window d.Ω l.Y,
    (∀ n, (B n).intensity = (l.Λ u).restrict (l.W n)) ∧
    (∀ n k ω, (l.w k n ω).Perm (((B n).points ω).tuples k)) ∧
    (∀ n, Poisson.Local (B n) l.model) ∧
    (∀ n, Poisson.Free (B n) (d.law E Z u) l.model) ∧
    Poisson.Exhausts B l.model (d.law E Z u)

end Subthree.Run
