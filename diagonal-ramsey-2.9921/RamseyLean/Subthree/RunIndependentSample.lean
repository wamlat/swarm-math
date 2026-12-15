import Subthree.RunCountRealization

/-! The graph decomposition alone provides a joint sample with the signed jump representation and prefix independence. -/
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

theorem ThreePieces.independent_sample (h : R.ThreePieces E F Z) (r : Recipes R F)
    (hx : AEMeasurable X (pairLaw R.rowWeights)) :
    ∃ (C : CountChoice R E) (p : ℕ → Level R.Row) (hp : Monotone p),
      Prepared (R.side Z) (R.side Z) p ∧ r.prepared Z p ∧ r.visible p ∧ C.Visible p ∧
        C.Realized (d := r.withHistory C.data hp hx) (r.tracks C.data hp hx) Z := by
  obtain ⟨C⟩ := h.count_choice
  obtain ⟨q,hq⟩ := C.levels
  obtain ⟨p,hp,hq',hv,hd,hg,ht⟩ := r.levels Z (r.tests Z C.data) q
  have hs := hq p hq'
  exact ⟨C,p,hp,hd,hg,hv,hs,C.realization h hp hx hg hv hs ht⟩

end Subthree.Run
