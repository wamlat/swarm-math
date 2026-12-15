import Subthree.RunChoiceCap

/-! A single integrable majorant independent of the mark predicate bounds the fixed-threshold sums. -/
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

def CountChoice.shiftCap (C : CountChoice R E) (j : Bool) (q k m : ℕ) :=
  (k:ℝ) * (C.readCap q m j + C.readCap q m (!j))

lemma CountChoice.shiftCap_nn (C : CountChoice R E) (j : Bool) (q k m : ℕ) :
    0 ≤ C.shiftCap j q k m :=
  mul_nonneg (Nat.cast_nonneg _) (add_nonneg (C.read_cap q m j).1 (C.read_cap q m (!j)).1)

lemma CountChoice.totals_bound (C : CountChoice R E) (J : JumpData d E Z)
    (j : Bool) (ht : t ∈ Set.Icc (0:ℝ) 1) (hm : 1 ≤ M) (q m : ℕ)
    (B : Set (Fin k → Prefix.Space)) (z : Reading) (x : Point (Pair R.Row)) :
    |C.totals J j t M q m B z x| ≤
      bulk k (J.lengthAt q x) M (C.shiftCap j q k m) (J.baseScore j t x) := by
  apply z.sum_bound j _ hm _ _ (C.shiftCap_nn j q k m)
  · apply (card_le_card (J.paths.marked_sub q B (d.sample E Z x))).trans
    exact (choices_bound _ _).trans_eq (by rw [card_range]; rfl)
  exact fun a _ => remove_bound a j ht _ (v := fun b => C.lossAt q m b x)
    (A := C.readCap q m) fun b l => C.lossAt_bound q m b x l

lemma CountChoice.GraphJumps.totals_int (h : C.GraphJumps J)
    (j : Bool) (ht : t ∈ Set.Icc (0:ℝ) 1) (hm : 1 ≤ M) (q m : ℕ)
    (hb : MeasurableSet B) (z : Reading) :
    Integrable (C.totals J j t M q m B z) (pairLaw R.rowWeights) :=
  (h.bulk_int j t M (C.shiftCap j q k m) q k).mono'
    (C.totals_meas J j t M q m hb z).aestronglyMeasurable
    (Eventually.of_forall fun x => (Real.norm_eq_abs _).trans_le (C.totals_bound J j ht hm q m B z x))

end Subthree.Run
