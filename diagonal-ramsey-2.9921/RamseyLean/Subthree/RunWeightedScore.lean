import Subthree.PrefixSizeMoments

/-! The undeleted score times the number of possible tuples has bounded second moment. -/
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

lemma weighted_score (R : Run P) (G : Bool → R.Scores) (j : Bool) (t : ℝ)
    {N : ∀ i, Pair R.Row i → ℝ} (h : Square (Loeb.draws R.rowWeights) (fun i w => N i w ^ 2)) :
    Square (Loeb.draws R.rowWeights)
      (fun i w => N i w * flatten (R.modeScore G (.deleted j t)) i w) := by
  apply ((fourth_pair h (R.overlap_fourth j)).plus
    ((fourth_pair h (R.overlap_fourth (!j))).scale t)).congr
  apply Eventually.of_forall
  intro i
  funext w
  change _ = N i w * (flatten (R.overlapScore j) i w + t * flatten (R.overlapScore (!j)) i w)
  ring

def bulk (k n : ℕ) (M A x : ℝ) := (n:ℝ)^k * (M * (1 + (|x| + A)))

lemma bulk_square (R : Run P) (G : Bool → R.Scores) (j : Bool) (t M A : ℝ)
    (N : ∀ i, Pair R.Row i → ℕ) (h : ∀ k : ℕ,
      Square (Loeb.draws R.rowWeights) (fun i w => (N i w:ℝ)^k)) (k : ℕ) :
    Square (Loeb.draws R.rowWeights) (fun i w =>
      bulk k (N i w) M A (flatten (R.modeScore G (.deleted j t)) i w)) := by
  have hd := h (k*2)
  simp only [pow_mul] at hd
  apply ((((h k).scale (1+A)).plus (R.weighted_score G j t hd).abs).scale M).congr
  apply Eventually.of_forall
  intro i
  funext w
  rw [abs_mul,abs_of_nonneg (by positivity),bulk]
  ring

end Subthree.Run
