import Subthree.RunStagesRare

/-! Use finite selections of active positions. An admissible sequence of selections agrees with the true test whenever the extended prefix is read correctly. -/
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
variable {C : CountChoice R E} {J : JumpData d E Z}
variable {q k : ℕ} {j : Bool} {M t : ℝ} {B : Set (Fin k → Prefix.Space)}
variable {A : Set (Point (Pair R.Row))}
variable {r : ℕ} {h : q ≤ r} {T : Set (Fin k → Mark r)} {z : Reading}

abbrev CountChoice.Selections (C : CountChoice R E) (q k : ℕ) :=
  ∀ i, Pair R.Row i → Finset (Fin k → Pos C.lists q i)

def CountChoice.selected (C : CountChoice R E) (j : Bool) (t M : ℝ) (m : ℕ)
    (V : C.Selections q k) (z : Reading) (i : ℕ) (w : Pair R.Row i) :=
  ∑ a ∈ V i w, C.pay j t M q m z i w a

def CountChoice.failureAt (C : CountChoice R E) (r : ℕ) :=
  (C.sideList r true).failure (C.sideList r false)

structure CountChoice.Stages (C : CountChoice R E) (h : q ≤ r) (T : Set (Fin k → Mark r))
    (V : ℕ → C.Selections q k) : Prop where
  size : ∀ a i w, (V a i w).card ≤ (active C.lists q i w).card ^ k
  exact : ∀ a, ∀ᶠ i in U, ∀ w, w ∉ C.failureAt r a i → V a i w = tested C.lists h T i w

theorem CountChoice.GraphJumps.fixed (g : C.GraphJumps J) (j : Bool)
    (t : ℝ) (hm : 1 ≤ M) (m : ℕ) (H : Event (Pair R.Row)) {U' : ℕ → C.Selections q k}
    (hs : C.Stages h T U')
    (hv : ∀ a, R.Represents (R.regularScore E) j t M H (C.selected j t M m (U' a))) :
    R.Achieves (R.regularScore E) j t M (C.report J j t M q m (Loeb.lift H) ((heads r) ⁻¹' T)) := by
  refine Achieves.of_rare (D := C.failureAt r) (g.union_average j t hm h m T H) hv
    (C.majorant_square j t M q m k) (C.union_bound j t hm h m T) ?_
    (Lists.failure_zero (C.sideList r true) (C.sideList r false) rfl R.pwr_limit) ?_
  · intro a
    filter_upwards [C.selection_bound j t hm q m k] with i hi w z
    exact hi w z _ (hs.size a i w)
  intro a
  filter_upwards [hs.exact a] with i hi w hw z
  rw [selected,hi w hw]
  rfl

end Subthree.Run
