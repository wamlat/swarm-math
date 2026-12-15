import Subthree.RunVerifiedRegular

/-! Realize both regular comparison fields for the actual graph sequence while retaining any additional countable tests, levels and observations. -/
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

variable {ι κ : Type} [Countable ι] [Countable κ] {A : Type}
  [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]

theorem ThreePieces.regular_realization (h : R.ThreePieces E F Z) (r : Recipes R F)
    (T : ι → TestArray R.rowWeights) (q : κ → Level R.Row)
    (V : Point (Pair R.Row) → A) (hv : AEMeasurable V (pairLaw R.rowWeights)) :
    ∃ (p : ℕ → Level R.Row) (hp : Monotone p),
      let d := r.extend hp hv
      (∀ k, ∀ᶠ n in atTop, q k ≤ p n) ∧ (∀ j, (T j).ready p) ∧
      d.prepared Z ∧ r.prepared Z p ∧ r.visible p ∧
      ∀ l : Marks d,
        (∀ᵐ u ∂d.ρ, Nonempty (Marginal.Laws l.model (d.law E Z u))) ∧
        (∀ᵐ u ∂d.ρ, 0 ≤ d.cov E Z u →
          Compare.Associated ((d.law E Z u).map (Compare.pair l.model))) := by
  obtain ⟨p,hp,hq,hm,hd,hr,ht⟩ := r.levels Z T q
  exact ⟨p,hp,hq,ht,hd,hr,hm,h.regular_fields hd hr hm (r.observed hp hv E Z)⟩

end Subthree.Run
