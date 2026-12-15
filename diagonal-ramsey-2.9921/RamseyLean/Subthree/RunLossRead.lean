import Subthree.RunRecordsMeas

/-! Measurability and uniform bounds for the losses at a fixed threshold. -/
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

def CountChoice.readCap (C : CountChoice R E) (q m : ℕ) (j : Bool) :=
  R.lostCap (C.sideList q false) j m

lemma CountChoice.read_cap (C : CountChoice R E) (q m : ℕ) (j : Bool) :
    0 ≤ C.readCap q m j ∧ ∀ᶠ i in U, ∀ l w,
      |readAt C.lists q (C.removal q m j) l i w| ≤ C.readCap q m j := by
  obtain ⟨hm,h⟩ := lost_cap (R := R) (S := C.sideList q false) rfl j m
  exact ⟨hm,h.mono fun _ hi => read_bound _ hm hi⟩

lemma CountChoice.lossAt_meas (C : CountChoice R E) (q m : ℕ) (j : Bool) (l : ℕ) :
    AEMeasurable (fun x => C.lossAt q m j x l) (pairLaw R.rowWeights) := by
  have h : Square (Loeb.draws R.rowWeights) (readAt C.lists q (C.removal q m j) l) :=
    square_bounded ((C.read_cap q m j).2.mono fun _ hi => hi l)
  exact h.converges.meas.aemeasurable

lemma CountChoice.lossAt_bound (C : CountChoice R E) (q m : ℕ) (j : Bool)
    (x : Point (Pair R.Row)) (l : ℕ) :
    |C.lossAt q m j x l| ≤ C.readCap q m j := by
  have h : ∀ᶠ i in U, |sampled (readAt C.lists q (C.removal q m j) l) x i| ≤
      C.readCap q m j := (C.read_cap q m j).2.mono fun _ hi => hi l _
  exact le_of_tendsto (Ultra.Bounded.converges ⟨_,h⟩).abs h

end Subthree.Run
