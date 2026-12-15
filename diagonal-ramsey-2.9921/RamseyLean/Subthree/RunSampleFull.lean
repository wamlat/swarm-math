import Subthree.PathIntensityEach

/-! Pull a measurable almost sure assertion from the conditional outcomes back to the original sampled row pair. -/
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
variable {C : CountChoice R E} {J : JumpData d E Z}

theorem JointSample.full (d : JointSample R) (E Z : Projector R.Row) {P : d.Ω → Prop}
    (hp : MeasurableSet {ω | P ω}) (h : ∀ᵐ u ∂d.ρ, ∀ᵐ ω ∂d.law E Z u, P ω) :
    ∀ᵐ x ∂pairLaw R.rowWeights, P (d.sample E Z x) := by
  have hs := d.sample_meas E Z
  apply ae_of_ae_map hs
  rw [← condDistrib_comp_map (project_meas d.levels).aemeasurable hs,Measure.ae_comp_iff hp]
  exact h

lemma JumpData.track_ne (J : JumpData d E Z) (q : ℕ) (x : Point (Pair R.Row))
    {l : ℕ} (hl : l < J.lengthAt q x) : J.pathAt x l ≠ 0 :=
  visible_nonzero q ((J.paths.visible_iff q l (d.sample E Z x)).mpr hl)

end Subthree.Run
