import Subthree.PivotDrawsError

/-! Independent products on the retained graph rows. Their column means converge to one in mean square. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)
open Residual Residual.Pivot Tensor
open _root_.Matrix
variable {R} {j : Bool} {S : R.Scores}
open Observe Cells
variable {k : ℕ}

abbrev Tuple (R : Run P) (k i : ℕ) := Fin k → R.Row i

def sample (R : Run P) (k i : ℕ) : Weights (R.Tuple k i) := draws k (R.rowWeights i)

def Factor.together (a : R.Factor j) (i : ℕ) (v : R.Tuple k i) :=
  product (fun _ => a.g i) v

def Factor.mass (a : R.Factor j) (i : ℕ) (v : R.Tuple k i) :=
  (R.columnWeights j i).mean (a.together i v)

def Factor.effect (a : R.Factor j) (i : ℕ) (v : R.Tuple k i) (w : R.Row i) :=
  Ent.action (R.columnWeights j i) ((R.x i).entries j) (a.together i v) w

def totalScore (R : Run P) (S : R.Scores) (i : ℕ) (v : R.Tuple k i) (w : R.Row i) :=
  ∑ l, S i w (v l)

theorem Factor.together_nn (a : R.Factor j) (k : ℕ) :
    ∀ᶠ i in U, ∀ (v : R.Tuple k i) y, 0 ≤ a.together i v y := by
  filter_upwards [a.nn] with i hi v y
  unfold together Pivot.product
  exact prod_nonneg fun l _ => hi (v l) y

theorem Factor.mass_square (a : R.Factor j) (k : ℕ) :
    Tendsto (fun i => Weighted.energy (R.sample k i) (fun v => a.mass i v - 1)) U (𝓝 0) :=
  joint_mass (k := k) (f := fun _ => a.g) (a₀ := fun _ => a.linear)
    (fun _ => a.expansion) R.pwr_limit

theorem Factor.linear_square (a : R.Factor j) (k : ℕ) :
    Tendsto (fun i => (R.sample k i).mean fun v => (R.rowWeights i).mean fun w =>
      (a.effect i v w - R.totalScore a.response i v w)^2) U (𝓝 0) :=
  linear_action (k := k) (f := fun _ => a.g) (a₀ := fun _ => a.linear)
    (fun _ => a.expansion) (R.graph_centred j) (R.graphBound_pos j) (R.graph_bounds j)

end Subthree.Run
