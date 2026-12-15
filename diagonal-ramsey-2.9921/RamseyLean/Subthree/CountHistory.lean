import Subthree.RunCountLimit

/-! Add the canonical history to both score readings and the square recipes, preserving any extra observations. -/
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
variable {r : Recipes R F} {A : Type} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  {X : Point (Pair R.Row) → A}

def Recipes.withHistory (r : Recipes R F) (D : Series R.rowWeights R.pwr)
    (hp : Monotone p) (hx : AEMeasurable X (pairLaw R.rowWeights)) :=
  r.extend hp ((history_meas (D.source R.pwr_limit)).aemeasurable.prodMk hx)

def Recipes.tracks (r : Recipes R F) (D : Series R.rowWeights R.pwr)
    (hp : Monotone p) (hx : AEMeasurable X (pairLaw R.rowWeights)) :
    Paths (r.withHistory D hp hx).Ω :=
  clean (H := fun ω => ω.2.2.2.1) measurable_snd.snd.snd.fst

theorem Recipes.capture (r : Recipes R F) (D : Series R.rowWeights R.pwr)
    (hp : Monotone p) (hx : AEMeasurable X (pairLaw R.rowWeights)) (E Z : Projector R.Row) :
    Captures (D.source R.pwr_limit) ((r.withHistory D hp hx).sample E Z)
      (r.tracks D hp hx).data :=
  captures_joint (f := fun ω : (r.withHistory D hp hx).Ω => ω.2.2.2.1) measurable_snd.snd.snd.fst
    (Eventually.of_forall fun _ => rfl)

end Subthree.Run
