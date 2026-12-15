import Subthree.RunReadingBatch

/-! Attach the finite type label to the row tags before testing acceptance. -/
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
variable {I K : Type} [Fintype I] [Fintype K] {Y : R.Keeps i} {L₀ : ℝ}

lemma rowBatch_restrict (G : Bool → R.Scores) (j : Bool) (t M : ℝ)
    (D : TwoRow (R.Row i) I K) (Y : I → R.Keeps i) (z : Reading)
    (L : Level R.Row) (S : Set (L.Label × L.Label)) :
    (R.rowBatch G j t i (D.restrict (L.tag i) S) Y).total (z.box j M) =
      (Loeb.draws R.rowWeights i).mean (fun w =>
        mark (region L S) i w * ∑ u ∈ D.picks w, R.readingOn j t M i (Y u) z w) := by
  rw [rowBatch_read]
  apply congrArg (Loeb.draws R.rowWeights i).mean
  funext w
  rw [D.restrict_sum]
  simp only [mark,region,links,Set.mem_preimage]

end Subthree.Run
