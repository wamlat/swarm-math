import Subthree.RunSmallEntry

/-! Localize the vanishing cross moment to arbitrary internal rectangles, with no regularity requirements on the row sets. -/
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
open Tensor
variable {I : ℕ → Type} [∀ i, Fintype (I i)] {x y : ∀ i, R.Row i → Vec (I i)}

lemma family_mark (hx : Quad.Family R.rowWeights R.pwr x) (A : Event R.Row) :
    Quad.Family R.rowWeights R.pwr (fun i w => mark A i w • x i w) :=
  hx.mask _ fun i w => (abs_of_nonneg (mark_nn A i w)).le.trans (mark_le A i w)

theorem entry_rectangle (D : RowOp R.Row R.pwr) (hx : Quad.Family R.rowWeights R.pwr x)
    (hy : Quad.Family R.rowWeights R.pwr y) (A B : Event R.Row) :
    Tendsto (fun i => (draws R.rowWeights i).mean (masked (box A B)
      (fun i w => R.kernel D i w.1 w.2 * ⟪x i w.1,y i w.2⟫) i)) U (𝓝 0) := by
  apply (entry_zero D (family_mark hx A) (family_mark hy B)).congr'
  refine Eventually.of_forall fun i => ?_
  simp only [draws]
  rw [← Wick.squared_mean]
  apply congrArg (Wick.squared _).mean
  funext w
  rw [masked,mark_box,real_inner_smul_left,real_inner_smul_right]
  ring

end Subthree.Run
