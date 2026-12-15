import Subthree.RunSquareRecipes

/-! Every selected coefficient refers to the original common family of measured entries. -/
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

def Recipes.pick (r : Recipes R F) (n : ℕ) (j : Bool) (a : (r.D n j).A) : r.Index :=
  ⟨n,j,a⟩

def Recipes.block (r : Recipes R F) (n : ℕ) (j : Bool) (b : ℝ) : SquareBlock r.Index where
  A := (r.D n j).A
  s := r.pick n j
  c := (r.D n j).c
  b := b

lemma Recipes.selected (hr : Reads r.left r.right (d.sample E Z) H) (n : ℕ) (j : Bool) :
    Reads (r.D n j).left (r.D n j).right (d.sample E Z) (fun i => H (r.pick n j i)) :=
  ⟨hr.1,fun i => hr.2 (r.pick n j i)⟩

def Recipes.diff (r : Recipes R F) (n : ℕ) (j : Bool) (i : ℕ) (w : Pair R.Row i) :=
  (r.D n j).raw i w.1 w.2 - R.readPiece F j i w

lemma Recipes.difference (r : Recipes R F) (n : ℕ) (j : Bool) :
    ∀ᶠ i in U, (draws R.rowWeights i).mean (fun w => r.diff n j i w ^ 2) ≤ (1/2:ℝ)^n := by
  filter_upwards [r.error n j] with i hi
  unfold diff draws
  rw [R.readPiece_eq]
  have he (w : Pair R.Row i) : ((r.D n j).raw i w.1 w.2 -
      flatten (R.kernel (R.part F j)) i w)^2 =
      (R.kernel (R.part F j) i w.1 w.2 - (r.D n j).raw i w.1 w.2)^2 :=
    sub_sq_comm _ _
  simp_rw [he]
  exact (Wick.squared_mean (R.rowWeights i) (fun w v =>
    (R.kernel (R.part F j) i w v - (r.D n j).raw i w v)^2)).le.trans hi

end Subthree.Run
