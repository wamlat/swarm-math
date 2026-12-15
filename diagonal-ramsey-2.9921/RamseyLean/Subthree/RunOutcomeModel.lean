import Subthree.RunOutcome

/-! The model uses the graph prices, with residual score equal to the overlap minus the regular contribution. -/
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

def outcomeModel (R : Run P) (hφ : Measurable φ) (hb : ∀ j, Measurable (b j)) :
    Ramsey.Model Ω Y where
  colour ω := (φ ω).1
  regular j ω := (φ ω).2.2 j
  residual j ω := (φ ω).2.1 j - (φ ω).2.2 j
  jump := b
  colourMeas := hφ.fst
  regMeas j := (measurable_pi_apply j).comp hφ.snd.snd
  resMeas j := ((measurable_pi_apply j).comp hφ.snd.fst).sub
    ((measurable_pi_apply j).comp hφ.snd.snd)
  jumpMeas := hb
  D := R.edgePrice
  nonneg j := (R.edgePrice_pos j).le
  μ := weightPrice s
  J j := Subthree.J (R.limitingDen j)
  K j := Regular.cost (R.limitingDen j)
  combined := R.jointPrice
  combinedNonneg := (exp_pos _).le

lemma outcome_prices (R : Run P) (hφ : Measurable φ) (hb : ∀ j, Measurable (b j)) :
    R.ModelPrices (R.outcomeModel hφ hb) :=
  ⟨rfl,rfl,fun _ => rfl,fun _ => rfl,rfl⟩

lemma outcome_total (R : Run P) (hφ : Measurable φ) (hb : ∀ j, Measurable (b j))
    (j : Bool) (ω : Ω) : (R.outcomeModel hφ hb).totalScore j ω = (φ ω).2.1 j :=
  add_sub_cancel _ _

end Subthree.Run
