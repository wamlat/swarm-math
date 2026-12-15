import Subthree.LoebSquareOffset

/-! Choose one countable collection of the graph square approximations, with summable squared errors simultaneously for both colours. -/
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

structure Recipes (R : Run P) (F : Projector R.Row) where
  D : ℕ → Bool → SquareRecipe R.rowWeights R.quadIndex R.pwr
  error : ∀ n j, ∀ᶠ i in U, (R.rowWeights i).avg (fun w v =>
    (R.kernel (R.part F j) i w v - (D n j).raw i w v)^2) ≤ (1/2:ℝ)^n

theorem ThreePieces.recipes (h : R.ThreePieces E F Z) : Nonempty (Recipes R F) := by
  choose K hk he using fun (n : ℕ) j => h.approximate j (show (0:ℝ) < (1/2:ℝ)^n by positivity)
  choose D hd using fun n j => square_span R.pwr_limit (hk n j)
  exact ⟨⟨D,fun n j => by rw [hd]; exact (he n j).mono fun _ hi => hi.le⟩⟩

variable (r : Recipes R F)

abbrev Recipes.Index := Σ n : ℕ, Σ j : Bool, (r.D n j).A

def Recipes.left : Side R.rowWeights R.quadIndex r.Index where
  X i w a := (r.D a.1 a.2.1).x a.2.2 i w
  moments a := ((r.D a.1 a.2.1).hx a.2.2).moments

def Recipes.right : Side R.rowWeights R.quadIndex r.Index where
  X i w a := (r.D a.1 a.2.1).y a.2.2 i w
  moments a := ((r.D a.1 a.2.1).hy a.2.2).moments

def Recipes.visible (p : ℕ → Level R.Row) := ∀ n j, (r.D n j).visible p

end Subthree.Run
