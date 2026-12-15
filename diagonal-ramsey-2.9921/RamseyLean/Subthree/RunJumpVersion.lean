import Subthree.RunJumpSign

/-! Replace the signed jumps by their positive parts, preserving the representation and the independence on the original sample. -/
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

def CountChoice.positive (j : Bool) (y : Prefix.Space) := max (C.data.jump j y) 0

lemma CountChoice.positive_meas (j : Bool) : Measurable (C.positive j) :=
  (C.data.jump_meas j).max measurable_const

lemma CountChoice.positive_off (hu : s.u = 0) (y : Prefix.Space) :
    C.positive false y = 0 := by
  rw [CountChoice.positive,C.off hu y,max_self]

variable {C}

def CountChoice.Realized.jumps (hc : C.Realized (d := d) V Z)
    (hs : C.Nonnegative (d := d) V Z) : JumpData d E Z where
  paths := V
  jumps := C.positive
  meas := C.positive_meas
  nonneg _ _ := le_max_right _ _
  off := C.positive_off
  law := hc.1.mono fun _ hu => hu.1
  represents := by
    filter_upwards [hc.1,hs] with u ht he
    intro j
    apply (ht.2 j).1.congr (C.positive_meas j)
    exact (he j).mono fun _ hy => (max_eq_left hy).symm

theorem CountChoice.Realized.jump_independent (hc : C.Realized (d := d) V Z)
    (hs : C.Nonnegative (d := d) V Z) : (hc.jumps hs).Independent :=
  hc.independent C.positive_meas

end Subthree.Run
