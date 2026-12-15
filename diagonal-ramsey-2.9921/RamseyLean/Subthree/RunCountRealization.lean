import Subthree.RunCountIndependent

/-! The independent signed representation allows any further measurable standard Borel observations, before the row partition is chosen. -/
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
variable {r : Recipes R F} {H : r.Index → d.Ω → ℝ}
  {b : Bool → Prefix.Space → ℝ}
variable {A : Type} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
  {X : Point (Pair R.Row) → A}
variable (C : CountChoice R E)

theorem CountChoice.realization (h : R.ThreePieces E F Z)
    (hp : Monotone p) (hx : AEMeasurable X (pairLaw R.rowWeights))
    (hg : r.prepared Z p) (hv : r.visible p) (hs : C.Visible p)
    (ht : ∀ w, (r.tests Z C.data w).ready p) :
    C.Realized (d := r.withHistory C.data hp hx) (r.tracks C.data hp hx) Z :=
  C.realize h hg hv (r.observed hp
    ((history_meas (C.data.source R.pwr_limit)).aemeasurable.prodMk hx) E Z)
    (r.capture C.data hp hx E Z) hs ht

end Subthree.Run
