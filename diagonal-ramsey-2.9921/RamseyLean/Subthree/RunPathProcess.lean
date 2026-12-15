import Subthree.RunPathTests

/-! Assemble the marked process from jump data and the three remaining estimates on the canonical windows. -/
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
variable (J : JumpData d E Z)

theorem JumpData.process (h : R.ThreePieces E F Z) (hf : J.Free)
    (hr : J.Removes) (ht : J.Tests) : ∃ l : Marks d, l.Process E Z := by
  obtain ⟨φ,hφ,he⟩ := J.exhausts
  refine ⟨J.marks φ,J.limits h φ hφ hr ht,?_⟩
  filter_upwards [hf,he] with u hu hh
  obtain ⟨hp,hx⟩ := hh
  exact ⟨hp.series J.cover φ,hp.series_intensity J.cover φ,hp.series_perm J.cover φ,
    fun n => hp.capped_local J.model J.nonneg (φ n),fun n => hu hp (φ n),hx⟩

end Subthree.Run
