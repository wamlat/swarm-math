import Subthree.RunGraphJumps

/-! A single graph sample realizes the regular laws, the nonnegative jumps, independence and the point-removal formula. -/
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

theorem ThreePieces.deletion_sample (h : R.ThreePieces E F Z) (r : Recipes R F)
    (hx : AEMeasurable X (pairLaw R.rowWeights)) :
    ∃ (C : CountChoice R E) (p : ℕ → Level R.Row) (hp : Monotone p),
      let d := r.withHistory C.data hp hx
      ∃ J : JumpData d E Z, C.GraphJumps J ∧ J.Free ∧ J.Removes ∧
        ∀ l : Marks d,
          (∀ᵐ u ∂d.ρ, Nonempty (Marginal.Laws l.model (d.law E Z u))) ∧
          (∀ᵐ u ∂d.ρ, 0 ≤ d.cov E Z u →
            Compare.Associated ((d.law E Z u).map (Compare.pair l.model))) := by
  obtain ⟨C,p,hp,hd,hg,hv,hs,hc⟩ := h.independent_sample r hx
  have ht := hc.graph h (r.capture C.data hp hx E Z) hs
  have hr := r.observed hp ((history_meas C.lists).aemeasurable.prodMk hx) E Z
  exact ⟨C,p,hp,_,ht,JumpData.free _ ht.independent,JumpData.removes _ ht.independent,
    h.regular_fields hd hg hv hr⟩

end Subthree.Run
