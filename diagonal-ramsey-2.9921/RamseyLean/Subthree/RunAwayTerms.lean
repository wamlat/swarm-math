import Subthree.RunOutsideRows

/-! The difference between the count approximation and its local mark is a finite sum of centred outside counts. -/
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
open Labels
variable {A : ℕ → Type} [∀ i, Fintype (A i)] {T S : Lists R.Row A R.pwr}
  {b : Bool → Prefix.Space → ℝ} {j : Bool}
variable {a b : ∀ i, A i → Finset (R.Col i)}
  {K : ∀ i, A i → R.Row i → R.Row i → ℝ}
variable {X Y : ℕ → R.Positions A} {H : R.Positions A}
variable {B : Prefix.Input R.rowWeights R.pwr} {q t : ℕ}
variable (C : CountChoice R E)

def CountChoice.task (q m : ℕ) (j : Bool) (a : (C.data.batch m j).A) : C.Amount q :=
  outsideTerm C.lists (le_max_left q (C.data.depth m j))
    ⟨C.data.loc m j a,Nat.lt_succ_of_le ((C.data.loc_le m j a).trans (le_max_right _ _))⟩
    ((C.data.batch m j).term a)

lemma CountChoice.away_eq (q m : ℕ) (j : Bool) :
    C.away q m j =
      fun i l w v => ∑ a, (C.data.batch m j).c a * C.task q m j a i l w v := by
  funext i l w v
  simp only [away,CountBatch.raw,localValue,atMark,Series.onMark,task,outsideTerm,
    mul_sub,sum_sub_distrib]

theorem CountChoice.away_null (hr : RootPairing C.lists) (q m : ℕ) (j : Bool) :
    R.NullHits (C.sideList q true) (C.sideList q false) (C.away q m j) := by
  rw [C.away_eq]
  apply NullHits.sum (K := C.task q m j)
  intro a
  exact hr.null _ _ _ (C.data.source_code R.pwr_limit ⟨m,j,a⟩)

end Subthree.Run
