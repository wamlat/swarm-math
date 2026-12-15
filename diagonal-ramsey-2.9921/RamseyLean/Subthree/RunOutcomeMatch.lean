import Subthree.RunOutcomeModel

/-! Additional observables may be carried on the same sample while preserving every unmasked test. -/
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

theorem ControlledScores.matching (h : R.ControlledScores G)
    (hφ : Measurable φ) (hb : ∀ j, Measurable (b j))
    (ho : AEMeasurable out (pairLaw R.rowWeights))
    (he : ∀ᵐ x ∂pairLaw R.rowWeights, φ (out x) = R.outcome G x) :
    R.Matches G out (R.outcomeModel hφ hb) := by
  refine ⟨ho,?_,?_,?_⟩
  · exact he.mono fun _ hx => congrArg Prod.fst hx.symm
  · intro j
    filter_upwards [he,(R.overlap_square j).converges] with x hx hs
    rw [outcome_total,hx]
    exact hs
  · intro j
    filter_upwards [he,(h j).converges] with x hx hs
    change Tendsto _ _ (𝓝 ((φ (out x)).2.2 j))
    rw [hx]
    exact hs

lemma ControlledScores.basic (h : R.ControlledScores G) (hb : ∀ j, Measurable (b j)) :
    R.Matches G (R.outcome G) (R.outcomeModel (measurable_id (α := Outcome)) hb) :=
  h.matching measurable_id hb (outcome_meas h) (Eventually.of_forall fun _ => rfl)

end Subthree.Run
