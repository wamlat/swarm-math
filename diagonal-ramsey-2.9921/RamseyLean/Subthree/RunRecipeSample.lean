import Subthree.RunRecipeLevels

/-! Realize every entry and any further standard Borel observation on the same draw of two graph rows. -/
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
variable {r : Recipes R F} {H : r.Index → d.Ω → ℝ}

variable {A : Type} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  {V : Point (Pair R.Row) → A}

def Recipes.extend (r : Recipes R F) (hp : Monotone p)
    (hv : AEMeasurable V (pairLaw R.rowWeights)) : JointSample R :=
  JointSample.extend hp ((coordinates_meas r.left r.right).prodMk hv)

def Recipes.read (r : Recipes R F) (hp : Monotone p)
    (hv : AEMeasurable V (pairLaw R.rowWeights)) (i : r.Index) (ω : (r.extend hp hv).Ω) :=
  ω.2.2.1 i

theorem Recipes.observed (r : Recipes R F) (hp : Monotone p)
    (hv : AEMeasurable V (pairLaw R.rowWeights)) (E Z : Projector R.Row) :
    Reads r.left r.right ((r.extend hp hv).sample E Z) (r.read hp hv) := by
  refine ⟨(r.extend hp hv).sample_meas E Z,fun i => ⟨?_,(single_square _ _ _).converges⟩⟩
  exact (measurable_pi_apply i).comp measurable_snd.snd.fst

end Subthree.Run
