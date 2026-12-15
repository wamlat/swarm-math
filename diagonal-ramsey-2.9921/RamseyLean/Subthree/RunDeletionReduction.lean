import Subthree.RunDeletionSample

/-! The column deletion tests on these samples suffice for the comparison theorem. -/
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

def DeletionTests (R : Run P) (E Z : Projector R.Row) : Prop :=
  ∀ (C : CountChoice R E) (d : JointSample R) (J : JumpData d E Z), C.GraphJumps J → J.Tests

theorem ThreePieces.complete_of_deletion (h : R.ThreePieces E F Z)
    (ht : R.DeletionTests E Z) :
    ∃ (d : JointSample R) (l : Marks d), l.Complete E Z := by
  obtain ⟨r⟩ := h.recipes
  obtain ⟨C,p,hp,J,hc,hf,hm,hr⟩ := h.deletion_sample r
    (X := fun _ => ()) measurable_const.aemeasurable
  obtain ⟨l,hl⟩ := J.process h hf hm (ht C _ J hc)
  exact ⟨_,l,hl.tests,(hr l).1,(hr l).2,hl.noise⟩

theorem hasLimit_of_deletion (R : Run P)
    (h : ∀ E F Z, R.ThreePieces E F Z → R.DeletionTests E Z) : R.HasLimit :=
  R.hasLimit_of_marks fun E F Z hs => hs.complete_of_deletion (h E F Z hs)

end Subthree.Run
