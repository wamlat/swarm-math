import Subthree.RunSquareLimit

/-! Regular laws on the common sample reduce to Gaussianity of the measured entries, their cross moments, and nonnegativity of the finite square tests. -/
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

theorem ThreePieces.recipe_comparison (h : R.ThreePieces E F Z) (hd : d.prepared Z)
    (l : Marks d) (hv : r.visible d.levels) (hr : Reads r.left r.right (d.sample E Z) H)
    (hg : ∀ᵐ u ∂d.ρ, Family (d.law E Z u) (Sum.elim d.gauss H))
    (ho : ∀ᵐ u ∂d.ρ, ∀ j i, (∫ ω, d.gauss j ω * H i ω ∂d.law E Z u) = 0)
    (hs : ∀ᵐ u ∂d.ρ, ∀ n j,
      SquareTests (d.law E Z u) (fun i => H (r.pick n j i)) (d.quad j)) :
    (∀ᵐ u ∂d.ρ, Nonempty (Marginal.Laws l.model (d.law E Z u))) ∧
    (∀ᵐ u ∂d.ρ, 0 ≤ d.cov E Z u →
      Compare.Associated ((d.law E Z u).map (Compare.pair l.model))) := by
  obtain ⟨b,_,ht⟩ := h.signed_limit hv hr
  apply h.regular_blocks (H := H) hd l
  filter_upwards [hg,ho,hs,ht] with u hu h1 h2 h3
  exact ⟨hu,h1,fun n j => r.block n j (b n j u),fun j => ⟨fun n => h2 n j,h3 j⟩⟩

end Subthree.Run
