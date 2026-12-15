import Subthree.RunCountChoice

/-! The signed jump representation holds on the joint sample with any extra measurable standard Borel observation. -/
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

variable (C : CountChoice R E)

theorem CountChoice.signed (hc : Captures C.lists (d.sample E Z) V.data)
    (hp : C.Visible d.levels) : C.Signed (d := d) V Z :=
  (hc.law R.pwr_limit hp.1 d.nested (d.sample_meas E Z)).and
    (C.approx.represents hc hp.1 hp.2)

theorem CountChoice.sample (r : Recipes R F) (Z : Projector R.Row)
    (hp : Monotone p) (hx : AEMeasurable X (pairLaw R.rowWeights)) (hv : C.Visible p) :
    C.Signed (d := r.withHistory C.data hp hx) (r.tracks C.data hp hx) Z :=
  C.signed (r.capture C.data hp hx E Z) hv

theorem ThreePieces.signed_sample (h : R.ThreePieces E F Z) (r : Recipes R F)
    (hx : AEMeasurable X (pairLaw R.rowWeights)) :
    ∃ C : CountChoice R E, ∃ q : C.Requirements → Level R.Row,
      ∀ p : ℕ → Level R.Row, ∀ hp : Monotone p, (∀ k, ∀ᶠ m in atTop, q k ≤ p m) →
        C.Signed (d := r.withHistory C.data hp hx) (r.tracks C.data hp hx) Z := by
  obtain ⟨C⟩ := h.count_choice
  obtain ⟨q,hq⟩ := C.levels
  exact ⟨C,q,fun p hp ht => C.sample r Z hp hx (hq p ht)⟩

end Subthree.Run
