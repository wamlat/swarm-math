import Subthree.RunSquareEntry

/-! The signed approximations from the actual graph decomposition converge in conditional mean square for almost every pair of types. -/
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

theorem ThreePieces.signed_limit (h : R.ThreePieces E F Z) (hv : r.visible d.levels)
    (hr : Reads r.left r.right (d.sample E Z) H) :
    ∃ b : ℕ → Bool → d.X → ℝ, (∀ n j, Measurable (b n j)) ∧
      ∀ᵐ z ∂d.ρ, ∀ j, Tendsto (fun n => Loeb.second (d.law E Z z)
        ((r.block n j (b n j z)).estimate H - d.quad j)) atTop (𝓝 0) := by
  choose b hb hl using fun n j => SquareRecipe.offset (hv n j) (Recipes.selected hr n j)
  refine ⟨b,hb,ae_all_iff.mpr fun j => ?_⟩
  let g (n) (w : d.X × d.Ω) :=
    (r.block n j (b n j w.1)).estimate H w.2 - d.quad j w.2
  have hm (n) : Measurable (g n) :=
    (signed_meas (Recipes.selected hr n j) (hb n j)).sub ((d.quad_meas j).comp measurable_snd)
  have hc (n) : Converges (draws R.rowWeights) (r.diff n j)
      (fun x => g n (project d.levels x,d.sample E Z x)) := by
    filter_upwards [hl n j,((h.quadratics d).2 j).2] with x hk hq
    exact hk.sub hq
  exact fibre_limit (p := d.levels) (Y := d.sample E Z) (G := g) (D := fun n => r.diff n j)
    (d := fun n => (1/2:ℝ)^n) hr.1 hm hc (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)) fun n => r.difference n j

end Subthree.Run
