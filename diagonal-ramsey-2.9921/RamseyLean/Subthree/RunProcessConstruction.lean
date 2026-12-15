import Subthree.RunMarkedProcess

/-! The common type selection can be carried out after specifying the marked observations and any countable extra requirements. -/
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

def ProcessConstruction (R : Run P) (E F Z : Projector R.Row) : Prop :=
  ∀ r : Recipes R F, ∃ (ι κ A : Type) (_ : Countable ι) (_ : Countable κ)
    (_ : MeasurableSpace A) (_ : StandardBorelSpace A) (_ : Nonempty A)
    (T : ι → TestArray R.rowWeights) (q : κ → Level R.Row)
    (V : Point (Pair R.Row) → A) (hv : AEMeasurable V (pairLaw R.rowWeights)),
    ∀ (p : ℕ → Level R.Row) (hp : Monotone p), (∀ k, ∀ᶠ n in atTop, q k ≤ p n) →
      (∀ j, (T j).ready p) → Prepared (R.side Z) (R.side Z) p → r.prepared Z p → r.visible p →
      ∃ l : Marks (r.extend hp hv), l.Process E Z

theorem ThreePieces.marked_sample (h : R.ThreePieces E F Z) (hc : R.ProcessConstruction E F Z) :
    ∃ (d : JointSample R) (l : Marks d), l.Complete E Z := by
  obtain ⟨r⟩ := h.recipes
  obtain ⟨ι,κ,A,hi,hk,ma,sa,na,T,q,V,hv,hm⟩ := hc r
  obtain ⟨p,hp,hq,ht,hd,hr,hs,hf⟩ := h.regular_realization r T q V hv
  obtain ⟨l,hl⟩ := hm p hp hq ht hd hr hs
  exact ⟨_,l,hl.tests,(hf l).1,(hf l).2,hl.noise⟩

theorem hasLimit_of_processes (R : Run P)
    (h : ∀ E F Z, R.ThreePieces E F Z → R.ProcessConstruction E F Z) : R.HasLimit :=
  R.hasLimit_of_marks fun E F Z hs => hs.marked_sample (h E F Z hs)

end Subthree.Run
