import Subthree.LoebTripleSquare

/-! Uniform integrability for the projected graph test via its two vector representations. -/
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
variable {K T : Quad.Kernels R.Row}
  {x y : ∀ i, R.Row i → Vec (R.quadIndex i)}

def testProduct (R : Run P) (F : Projector R.Row) (j : Bool) (K : Quad.Kernels R.Row)
    (i : ℕ) (w : Pair R.Row i) := R.readPiece F j i w * (K i w.1 w.2)^2

theorem AdmissibleEntry.test_bound (h : R.AdmissibleEntry K) (F : Projector R.Row) (j : Bool) :
    Square (draws R.rowWeights) (R.testProduct F j K) := by
  obtain ⟨x,y,hx,hy,he⟩ := h
  let X : Side R.rowWeights R.quadIndex Unit := ⟨fun i w _ => x i w,fun _ => hx.moments⟩
  let Y : Side R.rowWeights R.quadIndex Unit := ⟨fun i w _ => y i w,fun _ => hy.moments⟩
  apply (triple_square (R.side F) (R.side F) X Y j ()).congr
  filter_upwards [he] with i hi
  funext w
  rw [testProduct,hi]
  rfl

end Subthree.Run
