import Subthree.PrefixJointTests

/-! The growth bounds of the actual graph decomposition give the mixed moment recursion at every prefix. -/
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

abbrev Recipes.words (r : Recipes R F) := Prefix.JointWords (Bool ⊕ r.Index)

def Recipes.tests (r : Recipes R F) (Z : Projector R.Row) (D : Series R.rowWeights R.pwr)
    (w : r.words) : TestArray R.rowWeights :=
  Prefix.jointTest (D.source R.pwr_limit) (joinSide (R.side Z) r.left)
    (joinSide (R.side Z) r.right) w

theorem ThreePieces.recurs (h : R.ThreePieces E F Z)
    (hr : Reads r.left r.right (d.sample E Z) H)
    (hc : Captures (D.source R.pwr_limit) (d.sample E Z) V.data)
    (ht : ∀ w, (r.tests Z D w).ready d.levels) :
    r.Recurs (d := d) E Z V H := by
  have hg := join_growth (X := R.side Z) (X' := r.left) (fun j => h.gram_growth j)
    (fun a => ((r.D a.1 a.2.1).hx a.2.2).growth)
  have hh := hc.thin (X := joinSide (R.side Z) r.left) (Z := joinSide (R.side Z) r.right)
    R.pwr_limit d.nested ht ((d.grams E Z).join hr) hg
  filter_upwards [hh] with u hu
  intro m
  exact (hu m).recurs

end Subthree.Run
