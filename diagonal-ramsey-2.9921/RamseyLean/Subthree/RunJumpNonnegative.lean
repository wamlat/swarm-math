import Subthree.CountNegativeCut

/-! The finite graph estimates and ordered point removal force both signed jumps to be nonnegative almost everywhere. -/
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

theorem CountChoice.sign_tests (h : Captures C.lists (d.sample E Z) V.data) :
    C.SignTests (d := d) V Z := by
  intro j l m
  let k := max l (C.data.depth m j)
  have hc := h.negative_count C.data m j (le_max_left l (C.data.depth m j))
    (le_max_right l (C.data.depth m j))
  exact local_sign (d := d) (E := E) (Z := Z)
    (Prefix.binary C.lists k true) (Prefix.binary C.lists k false) rfl rfl hc C.data.jump_meas j

theorem CountChoice.Realized.nonnegative {C : CountChoice R E}
    (hc : C.Realized (d := d) V Z) (h : R.ThreePieces E F Z)
    (hv : Captures C.lists (d.sample E Z) V.data) :
    C.Nonnegative (d := d) V Z :=
  hc.sign h (C.sign_tests hv)

end Subthree.Run
