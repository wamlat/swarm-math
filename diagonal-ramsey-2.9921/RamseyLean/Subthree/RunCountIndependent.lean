import Subthree.RunCountCumulants

/-! The regular score is independent of every prefix count array on almost every fibre of the prepared graph sample. -/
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

def CountChoice.Realized (V : Paths d.Ω) (Z : Projector R.Row) :=
  C.Signed (d := d) V Z ∧
    ∀ᵐ u ∂d.ρ, V.Independent (d.law E Z u) (Compare.pair (d.model C.data.jump_meas))

theorem CountChoice.realize (h : R.ThreePieces E F Z)
    (hp : r.prepared Z d.levels) (hv : r.visible d.levels)
    (hr : Reads r.left r.right (d.sample E Z) H)
    (hc : Captures C.lists (d.sample E Z) V.data) (hs : C.Visible d.levels)
    (ht : ∀ w, (r.tests Z C.data w).ready d.levels) :
    C.Realized (d := d) V Z := by
  have hz := C.signed hc hs
  exact ⟨hz,h.prefix_independent hp hv hr (hz.mono fun _ hu => hu.1)
    (h.recurs hr hc ht) C.data.jump_meas⟩

theorem CountChoice.Realized.independent {C : CountChoice R E}
    (h : C.Realized (d := d) V Z) (hb : ∀ j, Measurable (b j)) :
    ∀ᵐ u ∂d.ρ, V.Independent (d.law E Z u) (Compare.pair (d.model hb)) := h.2

end Subthree.Run
