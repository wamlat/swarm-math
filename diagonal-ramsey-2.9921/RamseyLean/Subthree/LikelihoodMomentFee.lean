import Subthree.LikelihoodDensityLog

/-! The cancellation between the offset and the quadratic term removes the first trace from every fixed moment estimate. -/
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

lemma offset_cancel (hx : x < 1) : offset x + penalty x ≤ 0 := by
  have he := sub_pos.mpr hx
  have hu := Real.log_le_sub_one_of_pos (inv_pos.mpr he)
  rw [Real.log_inv] at hu
  rw [offset,penalty]
  have hh : (1-x)⁻¹-1 = x/(1-x) := by field_simp; ring
  rw [hh] at hu
  rw [neg_div]
  linarith only [hu]

lemma penalty_bound (ht : 0 ≤ t) (hu : t < 1) (ha : a ∈ Set.Icc (0:ℝ) 1) :
    |penalty (t*a)| ≤ a/(1-t) := by
  have hx := mul_le_of_le_one_right ht ha.2
  have hy := mul_nonneg ht ha.1
  rw [penalty,abs_div,abs_neg,abs_of_nonneg hy,abs_of_pos (sub_pos.mpr (hx.trans_lt hu))]
  exact div_le_div₀ ha.1 (mul_le_of_le_one_left ha.1 hu.le) (sub_pos.mpr hu)
    (sub_le_sub_left hx _)

lemma moment_fee (ht : 0 ≤ t) (hu : t < 1) (ha : a ∈ Set.Icc (0:ℝ) 1) (k : ℕ) :
    (k:ℝ)*offset (t*a) - log (1-(k:ℝ)*penalty (t*a)) ≤
      ((k:ℝ)/(1-t))^2 * a^2 := by
  have hx := (mul_le_of_le_one_right ht ha.2).trans_lt hu
  have hy := mul_nonneg ht ha.1
  have hp := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) k) (penalty_nn hy hx)
  apply le_trans (b := Regular.f ((k:ℝ)*penalty (t*a)))
  · unfold Regular.f
    linarith only [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg (α := ℝ) k) (offset_cancel hx)]
  apply (fee_upper (hp.trans_lt zero_lt_one)).trans
  apply (div_le_self (sq_nonneg _) (by linarith only [hp])).trans
  rw [← mul_pow,← sq_abs ((k:ℝ)*_),abs_mul,Nat.abs_cast,div_mul_eq_mul_div,mul_div_assoc]
  exact pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left (penalty_bound ht hu ha)
    (Nat.cast_nonneg _)) _

end Chaos

end Subthree.Frob.Residual.Retain
