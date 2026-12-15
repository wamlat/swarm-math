import Subthree.RunMarkError

/-! Separate the regular score and the centered count away from the marked group. These terms must vanish against the position tests. -/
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

def CountChoice.away (q m : ℕ) (j : Bool) : C.Amount q :=
  fun i l w v => (C.data.batch m j).raw i w v - C.localValue q m j i l w v

def CountChoice.remainder (q m : ℕ) (j : Bool) : C.Amount q :=
  fun i l w v => R.regularScore E j i w v + C.away q m j i l w v

def CountChoice.RootEstimate :=
  ∀ q m j, ∀ H : C.Amount q, R.PositionTest (C.sideList q true) (C.sideList q false) H →
    Tendsto (C.testMean q (C.remainder q m j) H) U (𝓝 0)

lemma CountChoice.remainder_eq (q m : ℕ) (j : Bool) (i : ℕ)
    (l : Pos C.lists q i) (w v : R.Row i) :
    C.remainder q m j i l w v - C.errorAt q m j i l w v =
      R.overlapScore j i w v - C.localValue q m j i l w v := by
  rw [remainder,away,errorAt,R.readPiece_eq,← R.regular_split E j i w v,flatten]
  ring

end Subthree.Run
