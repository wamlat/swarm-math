import Subthree.RunJointSample

/-! The unmasked and covariance fields for every such extension follow from the graph sequence. -/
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
variable (d : JointSample R) {Y : Type} [MeasurableSpace Y] {b : Bool → Y → ℝ}

abbrev JointSample.model (hb : ∀ j, Measurable (b j)) : Ramsey.Model d.Ω Y :=
  R.outcomeModel (φ := fun ω : d.Ω => ω.1) measurable_fst hb

abbrev JointSample.cov (E Z : Projector R.Row) :=
  R.cross d.levels (d.sample E Z) d.gauss

lemma JointSample.prices (hb : ∀ j, Measurable (b j)) : R.ModelPrices (d.model hb) :=
  R.outcome_prices _ _

theorem JointSample.matches (E Z : Projector R.Row) (hb : ∀ j, Measurable (b j)) :
    R.Matches (R.regularScore E) (d.sample E Z) (d.model hb) :=
  (R.regular_controlled E).matching measurable_fst hb (d.sample_meas E Z)
    (Eventually.of_forall fun _ => rfl)

theorem JointSample.plain (E Z : Projector R.Row) (hb : ∀ j, Measurable (b j)) :
    R.UnmaskedLimits (R.regularScore E) d.C d.ρ (d.law E Z) (d.model hb) :=
  (d.matches E Z hb).unmasked d.nested

theorem JointSample.covariance (E Z : Projector R.Row) :
    Integrable (d.cov E Z) d.ρ ∧
    Tendsto (fun i => (R.frameFactors (R.regularScore E) Z i).pair) U
      (𝓝 (∫ u, d.cov E Z u ∂d.ρ)) :=
  cross_pair d.levels _ (d.grams E Z)

end Subthree.Run
