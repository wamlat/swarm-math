import Subthree.LikelihoodGeometricTail

/-! The complex covariance tilt has square modulus equal to a real tilt. Its effective variance is positive throughout the unit disk. -/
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
open scoped NNReal
variable {z : ℂ} {R : ℝ} {r₀ : ℝ≥0}

def realShift (z : ℂ) := 2 * (-z/(1-z)).re

def realOffset (z : ℂ) := -2 * log ‖1-z‖

lemma right_plane (hz : ‖z‖ < 1) : 0 < (1-z).re := by
  rw [Complex.sub_re,Complex.one_re]
  exact sub_pos.mpr (((le_abs_self _).trans (Complex.abs_re_le_norm z)).trans_lt hz)

lemma disk_ne (hz : ‖z‖ < 1) : 1-z ≠ 0 := by
  intro he
  have ht := right_plane hz
  rw [he,Complex.zero_re] at ht
  exact lt_irrefl _ ht

lemma shift_identity (hz : ‖z‖ < 1) :
    1-realShift z = (1-‖z‖^2)/‖1-z‖^2 := by
  have hh := pow_ne_zero 2 (norm_ne_zero_iff.mpr (disk_ne hz))
  rw [realShift,Complex.div_re,Complex.normSq_eq_norm_sq]
  rw [← add_div,← mul_div_assoc,eq_div_iff hh,sub_mul,div_mul_cancel₀ _ hh]
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply,Complex.neg_re,Complex.neg_im,Complex.sub_re,
    Complex.sub_im,Complex.one_re,Complex.one_im]
  ring

lemma realShift_lt (hz : ‖z‖ < 1) : realShift z < 1 := by
  apply sub_pos.mp
  rw [shift_identity hz]
  have hh := norm_pos_iff.mpr (disk_ne hz)
  exact div_pos (sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) hz (by decide))) (by positivity)

lemma offset_identity (hz : ‖z‖ < 1) :
    realOffset z - log (1-realShift z) = -log (1-‖z‖^2) := by
  have hh := norm_pos_iff.mpr (disk_ne hz)
  have hu : ‖z‖^2 < 1 := pow_lt_one₀ (norm_nonneg _) hz (by decide)
  rw [realOffset,shift_identity hz,Real.log_div (sub_pos.mpr hu).ne' (by positivity),Real.log_pow]
  push_cast
  ring

end Chaos

end Subthree.Frob.Residual.Retain
