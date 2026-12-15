import Subthree.RunUnionLimit

/-! A bound on the total mass of deleted columns controls the shift of either overlap and of the combined score. -/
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

lemma small_shift (R : Run P) (j : Bool) :
    ∀ᶠ i in U, ∀ (Y : R.Keeps i) (L : ℝ), R.SmallDeletion i Y L → ∀ w v,
      |R.overlapScore j i w v - R.maskedX i Y j w v| ≤ (2/R.c)^2 * L := by
  filter_upwards [R.matrix_input j] with i hi Y L hy w v
  have hh := Labels.masked_of_mass hi.size (div_nonneg (by norm_num) R.hc.le)
    hi.power hi.low (hy j) w v
  rw [← Labels.loss_compl] at hh
  exact hh

def deletedShift (R : Run P) (t L : ℝ) := (1 + |t|) * ((2/R.c)^2 * L)

lemma masked_shift (R : Run P) (G : Bool → R.Scores) (j : Bool) (t : ℝ) :
    ∀ᶠ i in U, ∀ (Y : R.Keeps i) (L : ℝ), R.SmallDeletion i Y L → ∀ w v,
      |R.maskedScore j t i Y w v| ≤ |R.modeScore G (.deleted j t) i w v| + R.deletedShift t L := by
  filter_upwards [R.small_shift j,R.small_shift (!j)] with i hi hu Y L hy w v
  rw [add_comm]
  apply sub_le_iff_le_add.mp
  apply (abs_sub_abs_le_abs_sub _ _).trans
  rw [abs_sub_comm]
  change |(R.overlapScore j i w v + t * R.overlapScore (!j) i w v) - _| ≤ _
  rw [maskedScore,add_sub_add_comm,← mul_sub,deletedShift,add_mul,one_mul]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  exact add_le_add (hi _ _ hy w v) (mul_le_mul_of_nonneg_left (hu _ _ hy w v) (abs_nonneg _))

end Subthree.Run
