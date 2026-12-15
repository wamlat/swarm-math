import Subthree.LikelihoodIntegralTest

/-! Control the energy removed by clipping and the entropy of the clipped exact density. -/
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
variable {l : Filter Sample} {Y : Matrix I I ℝ}
variable {p' : ℕ} {a : ℝ}
open Ent.Normal (turn turn_meas turn_pair turn_square)
open scoped ENNReal
open Ent.Normal (slide stretch slide_meas stretch_meas rent gain surplus fee)
open Regular.Rescale (weight weight_pos)
open Ent (Cost)
variable {σ x : ℝ}
variable {y N K : ℝ} {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {F G H : Ω → ℝ}

lemma clip_nearest (hy : y ∈ Set.Icc (0:ℝ) N) (x : ℝ) :
    |clipped N x - x| ≤ |y - x| := by
  rcases le_total x 0 with h|h
  · rw [clipped,max_eq_left ((min_le_left x N).trans h),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact (sub_le_sub hy.1 (le_refl x)).trans (le_abs_self _)
  rw [clipped,max_eq_right (le_min h (hy.1.trans hy.2))]
  rcases le_total x N with hu|hu
  · rw [min_eq_left hu,sub_self,abs_zero]
    exact abs_nonneg _
  rw [min_eq_right hu,abs_of_nonpos (sub_nonpos.mpr hu)]
  exact (neg_le_neg (sub_le_sub hy.2 (le_refl x))).trans (neg_le_abs _)

lemma clip_tail_exact (hN : 0 < N) (hy : 0 ≤ y) :
    (clipped N y - y)^2 ≤ (N^2)⁻¹ * y^4 := by
  rw [clipped,max_eq_right (le_min hy hN.le)]
  rcases le_total y N with h|h
  · rw [min_eq_left h,sub_self,zero_pow (by decide : 2 ≠ 0)]
    positivity
  rw [min_eq_right h,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
  exact (mul_le_mul (by nlinarith : (N-y)^2 ≤ y^2) (pow_le_pow_left₀ hN.le h _)
    (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)

lemma clip_entropy (hN : 1 ≤ N) (hy : 0 ≤ y) :
    Ent.xlog (clipped N y) ≤ Ent.xlog y := by
  rw [clipped,max_eq_right (le_min hy (zero_le_one.trans hN))]
  rcases le_total y N with h|h
  · rw [min_eq_left h]
  rw [min_eq_right h]
  exact mul_le_mul h (Real.log_le_log (zero_lt_one.trans_le hN) h) (Real.log_nonneg hN) hy

end Chaos

end Subthree.Frob.Residual.Retain
