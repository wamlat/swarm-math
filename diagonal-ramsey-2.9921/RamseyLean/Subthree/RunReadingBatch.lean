import Subthree.RunReadingBox

/-! One admissible batch uses the same candidate-dependent mask for every pair of tags of that candidate. -/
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

def rowBatch (R : Run P) (G : Bool → R.Scores) (j : Bool) (t : ℝ) (i : ℕ)
    (D : TwoRow (R.Row i) I K) (Y : I → R.Keeps i) : Ramsey.Batch (R.graph G i) where
  size := Fintype.card (I × K × K)
  box b :=
    let c := (Fintype.equivFin (I × K × K)).symm b
    R.rowBox G j t i (Y c.1) (D.left c) (D.right c)

lemma rowBatch_fits (G : Bool → R.Scores) (j : Bool) (t : ℝ) (D : TwoRow (R.Row i) I K)
    {Y : I → R.Keeps i} (hs : Fintype.card (I × K × K) ≤ R.pwr i ^ k)
    (hy : ∀ u, R.SmallDeletion i (Y u) L₀) :
    R.Fits G j t L₀ k i (R.rowBatch G j t i D Y) := by
  refine ⟨hs,fun b => ?_⟩
  exact rowBox_valid G j t (hy _) _ _

lemma rowBatch_read (G : Bool → R.Scores) (j : Bool) (t M : ℝ)
    (D : TwoRow (R.Row i) I K) (Y : I → R.Keeps i) (z : Reading) :
    (R.rowBatch G j t i D Y).total (z.box j M) =
      (Loeb.draws R.rowWeights i).mean
        (fun w => ∑ u ∈ D.picks w, R.readingOn j t M i (Y u) z w) := by
  have hh := (Fintype.equivFin (I × K × K)).symm.sum_comp (fun c =>
    z.box j M (R.rowBox G j t i (Y c.1) (D.left c) (D.right c)))
  apply hh.trans
  simp only [rowBox_value]
  exact D.mean (R.rowWeights i) (fun w u => R.readingOn j t M i (Y u) z w)

end Subthree.Run
