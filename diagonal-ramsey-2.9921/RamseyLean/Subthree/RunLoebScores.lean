import Subthree.RunLoebBatch

/-! Matching the two overlap scores, two regular scores and the one common colour on the same sample. -/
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
variable {Ω Y : Type} [MeasurableSpace Ω] [MeasurableSpace Y]
  {a : Ramsey.Model Ω Y} {out : Point (Pair R.Row) → Ω}

def edgeColour (R : Run P) (i : ℕ) (w : Pair R.Row i) :=
  (R.x i).C.edge w.1.val w.2.val

def flatten (K : R.Scores) (i : ℕ) (w : Pair R.Row i) := K i w.1 w.2

structure Matches (R : Run P) (G : Bool → R.Scores) (out : Point (Pair R.Row) → Ω)
    (a : Ramsey.Model Ω Y) : Prop where
  meas : AEMeasurable out (pairLaw R.rowWeights)
  colour : ∀ᵐ x ∂pairLaw R.rowWeights, label R.edgeColour x = a.colour (out x)
  total : ∀ j, Converges (draws R.rowWeights) (flatten (R.overlapScore j))
    (fun x => a.totalScore j (out x))
  regular : ∀ j, Converges (draws R.rowWeights) (flatten (G j))
    (fun x => a.regular j (out x))

theorem Matches.score (h : R.Matches G out a) (m : Ramsey.Mode) :
    Converges (draws R.rowWeights) (flatten (R.modeScore G m)) (fun x => a.score m (out x)) := by
  filter_upwards [ae_all_iff.mpr h.total,ae_all_iff.mpr h.regular] with x ht hr
  cases m with
  | both => exact (ht true).add (ht false)
  | mixed j r => exact (ht j).add ((hr (!j)).const_mul r)
  | single j r => exact (hr j).const_mul r
  | deleted j r => exact (ht j).add ((ht (!j)).const_mul r)

end Subthree.Run
