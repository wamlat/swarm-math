import Subthree.RunTypicalUpper

/-! Clamping the eigenvalues to the unit interval keeps the Frobenius bound. The squared error is controlled without a dimension factor. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B : Type} [Fintype A] [Fintype B] {s t L : ℝ} {u τ : ℕ → ℝ} {m n p q : ℕ}
variable {f g : ScalarTest}
open MeasureTheory ProbabilityTheory Regular Regular.Frame
variable {ε δ b c M r : ℝ} {p₁ p₂ e e' h : ScalarTest}
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] {v : Vec J} {T : Matrix I I ℝ}
  {φ : ℝ → ℝ}
open Quad (vectorize flatten)
open Ent.Normal (pair_inner)
variable {P : Matrix I I ℝ} {S : Vec (I × I)}
open Ent.Normal (positive_pair axes_pair axes_positive)
variable {d : ℝ} (X : Sample)
open Ent (HasMean)
variable {k : ℕ}

def Sample.theta (i : X.I) := clipped 1 (X.a i)

abbrev Sample.capped : Sample := {X with a := X.theta}

lemma Sample.theta_mem (i : X.I) : X.theta i ∈ Set.Icc (0:ℝ) 1 :=
  clipped_mem zero_le_one _

lemma Sample.capped_size : ‖X.capped.matrix‖ ≤ ‖X.matrix‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change ‖X.q.mat X.theta‖^2 ≤ ‖X.q.mat X.a‖^2
  rw [X.q.norm_sq,X.q.norm_sq]
  refine sum_le_sum fun i _ => ?_
  rcases le_total 0 (X.a i) with h|h
  · exact pow_le_pow_left₀ (X.theta_mem i).1 (max_le h (min_le_left _ _)) _
  rw [theta,clipped,max_eq_left ((min_le_left _ _).trans h)]
  simpa using sq_nonneg (X.a i)

lemma clamp_bound {a : ℝ} (he : 0 ≤ ε) (ha : a ≤ 1+ε) :
    (a-clipped 1 a)^2 ≤ (max 0 (-a))^2 + ε^2*a^2 := by
  unfold clipped
  rcases le_total a 0 with h|h
  · rw [max_eq_left ((min_le_left a 1).trans h),max_eq_right (neg_nonneg.mpr h),neg_sq,sub_zero]
    exact le_add_of_nonneg_right (by positivity)
  rw [max_eq_right (le_min h zero_le_one)]
  rcases le_total a 1 with hu|hu
  · rw [min_eq_left hu,sub_self,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [min_eq_right hu,← mul_pow]
  apply le_add_of_nonneg_of_le (sq_nonneg _)
  exact pow_le_pow_left₀ (sub_nonneg.mpr hu)
    ((by linarith : a-1 ≤ ε).trans (le_mul_of_one_le_right he hu)) _

lemma Sample.capped_error (he : 0 ≤ ε) (ha : ∀ i, X.a i ≤ 1+ε) :
    ‖X.matrix - X.capped.matrix‖^2 ≤ X.negative + ε^2 * ‖X.matrix‖^2 := by
  change ‖X.q.mat X.a - X.q.mat X.theta‖^2 ≤ _
  rw [← X.q.sub,X.q.norm_sq,negative,matrix,X.q.norm_sq,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => clamp_bound he (ha i)

end Chaos

end Subthree.Frob.Residual.Retain
