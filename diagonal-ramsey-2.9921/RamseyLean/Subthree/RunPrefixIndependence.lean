import Subthree.RunPrefixRecursion

/-! For the actual regular score, the only missing input to prefix independence is the mixed moment recursion. -/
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

theorem ThreePieces.prefix_independent (h : R.ThreePieces E F Z)
    (hp : r.prepared Z d.levels) (hv : r.visible d.levels)
    (hr : Reads r.left r.right (d.sample E Z) H)
    (hl : ∀ᵐ u ∂d.ρ, V.Law (d.law E Z u)) (hc : r.Recurs (d := d) E Z V H)
    (hb : ∀ j, Measurable (b j)) :
    ∀ᵐ u ∂d.ρ, V.Independent (d.law E Z u) (Compare.pair (d.model hb)) := by
  obtain ⟨a,_,ht⟩ := h.signed_limit hv hr
  rw [d.regular_coords hb]
  filter_upwards [h.recipe_gaussian hp hr,h.regular_lp d,hl,hc,ht] with u hg hq hd hm he
  intro k
  have hs : Bias.Separate (d.law E Z u) (Prefix.counts V.data k) (Sum.elim d.gauss H) :=
    Bias.Recurs.separate (hm k) (hd.factorials k) hg
  exact hs.regular (V := fun n j => r.block n j (a n j u)) (hd.factorials k)
    hg d.quad_meas (fun j => (hq j).2) he

end Subthree.Run
