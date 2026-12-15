import Subthree.RunSplitLimit

/-! The same estimate as for the limit gives a square bound for the graph statistic, uniformly in the finite mark event. -/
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

lemma CountChoice.onRows_bound (C : CountChoice R E) (q m : ℕ) :
    ∀ᶠ i in U, ∀ (w : Pair R.Row i) b l, |C.onRows q m i w b l| ≤ C.readCap q m b := by
  filter_upwards [eventually_all.mpr (fun b =>
    (lost_cap (R := R) (S := C.sideList q false) rfl b m).2)] with i hi
  exact fun w b l => hi b l w.1 w.2

lemma CountChoice.split_square (C : CountChoice R E)
    (j : Bool) (ht : t ∈ Set.Icc (0:ℝ) 1) (hm : 1 ≤ M)
    (h : q ≤ r) (m : ℕ) (T : Set (Fin k → Mark r)) (z : Reading) :
    Square (Loeb.draws R.rowWeights) (C.orderedSplit j t M h m T z) := by
  apply (R.bulk_square (R.regularScore E) j t M (C.shiftCap j q k m)
    (fun i w => (roots C.lists q i w).card) (root_powers C.lists q) k).dom
  filter_upwards [C.onRows_bound q m] with i hi w
  apply le_trans _ (le_abs_self _)
  apply z.sum_bound j _ hm _ _ (C.shiftCap_nn j q k m)
  · exact (card_filter_le _ _).trans (choices_bound _ _)
  exact fun a _ => remove_bound a j ht _ (hi w)

end Subthree.Run
