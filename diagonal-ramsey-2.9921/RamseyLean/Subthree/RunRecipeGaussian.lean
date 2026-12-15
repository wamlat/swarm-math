import Subthree.LoebJoinGaussian

/-! Conditional joint Gaussianity of all entries in both signed approximations and the two graph remainders. -/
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

def Recipes.prepared (r : Recipes R F) (Z : Projector R.Row) (p : ℕ → Level R.Row) :=
  Prepared (joinSide (R.side Z) r.left) (joinSide (R.side Z) r.right) p

theorem ThreePieces.recipe_gaussian (h : R.ThreePieces E F Z)
    (hp : r.prepared Z d.levels) (hr : Reads r.left r.right (d.sample E Z) H) :
    ∀ᵐ z ∂d.ρ, Family (d.law E Z z) (Sum.elim d.gauss H) :=
  Prepared.joined d.nested hp (d.grams E Z) hr
    (fun j => (h.regime j).diffuse)
    (fun a => ((r.D a.1 a.2.1).hx a.2.2).diffuse R.pwr_limit)
    (fun j => h.gram_growth j)
    (fun a => ((r.D a.1 a.2.1).hx a.2.2).growth)

end Subthree.Run
