import Subthree.RunCountSeries

/-! The signed jump built on the graph lists represents the entire count part on almost every fibre. -/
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
variable {D : Series R.rowWeights R.pwr} {V : Paths d.Ω}

lemma JointSample.count_observed (d : JointSample R) (E Z : Projector R.Row) (j : Bool) :
    Observed R.rowWeights (d.sample E Z) (R.readPiece E j) (d.countPart j) :=
  ⟨((d.counts E Z).2 j).1,((d.counts E Z).2 j).2⟩

lemma JointSample.count_lp (d : JointSample R) (E Z : Projector R.Row) (j : Bool) :
    ∀ᵐ u ∂d.ρ, MemLp (d.countPart j) 2 (d.law E Z u) := by
  have h := d.counts E Z
  filter_upwards [h.mixed_int d.levels h j j] with u hu
  rw [memLp_two_iff_integrable_sq (h.2 j).1.aestronglyMeasurable]
  simpa only [sq] using hu

theorem CountApproximation.represents (ha : R.CountApproximation E D)
    (hc : Captures (D.source R.pwr_limit) (d.sample E Z) V.data)
    (hp : Prefix.Ready (D.source R.pwr_limit) d.levels) (hv : D.Seen d.levels) :
    ∀ᵐ u ∂d.ρ, ∀ j,
      Represents V (d.law E Z u) (d.countPart j) (D.jump j) ∧
      ∀ᵐ y ∂V.intensity (d.law E Z u),
        Tendsto (fun m => D.value m j y) atTop (𝓝 (D.jump j y)) := by
  exact ae_all_iff.mpr fun j => hv.represents R.pwr_limit hc hp d.nested (d.sample_meas E Z)
    (ha j) (d.count_observed E Z j) (d.count_lp E Z j)

end Subthree.Run
