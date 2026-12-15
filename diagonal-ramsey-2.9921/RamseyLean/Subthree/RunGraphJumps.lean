import Subthree.RunJumpNonnegative

/-! The joint law retains the graph approximation, including its exact finite-prefix records and convergence to the nonnegative jumps. -/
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

structure CountChoice.GraphJumps (J : JumpData d E Z) : Prop where
  captures : Captures C.lists (d.sample E Z) J.paths.data
  visible : C.Visible d.levels
  independent : J.Independent
  limit : ∀ᵐ u ∂d.ρ, ∀ j, ∀ᵐ y ∂J.paths.intensity (d.law E Z u),
    Tendsto (fun m => C.data.value m j y) atTop (𝓝 (J.jumps j y))

theorem CountChoice.Realized.graph {C : CountChoice R E} (hc : C.Realized (d := d) V Z)
    (h : R.ThreePieces E F Z) (hv : Captures C.lists (d.sample E Z) V.data)
    (hp : C.Visible d.levels) :
    C.GraphJumps (hc.jumps (hc.nonnegative h hv)) := by
  have hs := hc.nonnegative h hv
  refine ⟨hv,hp,hc.jump_independent hs,?_⟩
  filter_upwards [hc.1,hs] with u h1 h2
  intro j
  filter_upwards [(h1.2 j).2,h2 j] with y hy he
  change Tendsto _ _ (𝓝 (max (C.data.jump j y) 0))
  rwa [max_eq_left he]

end Subthree.Run
