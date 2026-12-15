import Subthree.RunPathCenter

/-! Data on the common sample used by both the graph deletion tests and the compensated process. -/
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

structure JumpData (d : JointSample R) (E Z : Projector R.Row) where
  paths : Paths d.Ω
  jumps : Bool → Prefix.Space → ℝ
  meas : ∀ j, Measurable (jumps j)
  nonneg : ∀ j y, 0 ≤ jumps j y
  off : s.u = 0 → ∀ y, jumps false y = 0
  law : ∀ᵐ u ∂d.ρ, paths.Law (d.law E Z u)
  represents : ∀ᵐ u ∂d.ρ, ∀ j, Represents paths (d.law E Z u) (d.countPart j) (jumps j)

variable (J : JumpData d E Z)

abbrev JumpData.cover := boundedCover J.meas

abbrev JumpData.model := d.model J.meas

def JumpData.marks (φ : ℕ → ℕ) : Marks d where
  Y := Prefix.Space
  jump := J.jumps
  meas := J.meas
  off := J.off
  Λ x := J.paths.rate (d.law E Z x)
  sig _ := J.paths.rate_sigma _
  w := J.paths.lists J.cover φ
  W n := J.cover.window (φ n)

lemma JumpData.exhausts :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ u ∂d.ρ, ∃ hp : J.paths.Law (d.law E Z u),
      Poisson.Exhausts (hp.series J.cover φ) J.model (d.law E Z u) :=
  Paths.exhaustion (d.law E Z) J.model (J.law.and J.represents)

end Subthree.Run
