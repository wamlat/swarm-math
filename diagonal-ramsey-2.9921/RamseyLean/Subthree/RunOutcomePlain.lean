import Subthree.RunOutcomeMatch

/-! The run itself supplies the joint unmasked limits for any nested observations and any additional sampled coordinates. -/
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
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {a : Ramsey.Model Ω Y} {out : Point (Pair R.Row) → Ω}
variable {φ : Ω → Outcome} {b : Bool → Y → ℝ}
variable {E F Z : Projector R.Row}

theorem basic_unmasked (R : Run P) (E : Projector R.Row) {p : ℕ → Level R.Row} (hp : Monotone p)
    (hb : ∀ j, Measurable (b j)) :
    R.UnmaskedLimits (R.regularScore E) (codes hp) (typesLaw R.rowWeights p)
      (Loeb.kernel R.rowWeights p (R.outcome (R.regularScore E)))
      (R.outcomeModel (measurable_id (α := Outcome)) hb) :=
  ((R.regular_controlled E).basic hb).unmasked hp

theorem ThreePieces.unmarked (h : R.ThreePieces E F Z) (hp : Monotone p)
    [StandardBorelSpace Ω] [Nonempty Ω] (hφ : Measurable φ) (hb : ∀ j, Measurable (b j))
    (ho : AEMeasurable out (pairLaw R.rowWeights))
    (he : ∀ᵐ x ∂pairLaw R.rowWeights, φ (out x) = R.outcome (R.regularScore E) x) :
    Unmarked (R.graph (R.regularScore E)) (codes hp) (typesLaw R.rowWeights p)
      (Loeb.kernel R.rowWeights p out) (R.outcomeModel hφ hb) :=
  (((R.regular_controlled E).matching hφ hb ho he).unmasked hp).unmarked
    (R.outcome_prices _ _) h.regular_tilts

end Subthree.Run
