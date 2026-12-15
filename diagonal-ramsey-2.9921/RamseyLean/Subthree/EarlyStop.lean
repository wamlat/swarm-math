import Subthree.CellBridge

/-! The lower approximation can only increase when more
frequencies are retained. The last-amplitude correction pays for
each newly included term and the remaining correction. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

open Kernel

variable (p : Form) {d e : Data} {W V h : ℝ} {N n : ℕ}

lemma term_lower (d e : Data) (hh : 0 < h) {x : ℝ} (hx : 0 < x) :
    -(h*π⁻¹*(x^2)⁻¹*amplitude p d e x) ≤ 2*term p d e h x := by
  rw [neg_le,term,← mul_assoc,show 2*(h*(2*π)⁻¹*weight x) = h*π⁻¹*weight x by
    field_simp,← mul_neg]
  have hw := weight_pos x
  apply mul_le_mul_of_nonneg_left _ (by positivity : 0 ≤ h*π⁻¹*weight x) |>.trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weight_le hx.ne')
      (by positivity)) (amp_nn p d e x))
  exact (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans_eq (entry_norm p d e x))

lemma correction (hh : 0 < h) (hn : 0 < n) {A : ℝ} (ha : 0 ≤ A) :
    h*π⁻¹*((h*((n:ℝ)+1))^2)⁻¹*A + A/(π*h*((n:ℝ)+1)) ≤ A/(π*h*n) := by
  have hb := budget_drop (show 0 ≤ A/(π*h) by positivity) hn 0
  simp only [budget,Nat.cast_zero,zero_add,Nat.cast_one] at hb
  rw [add_comm (1:ℝ) (n:ℝ)] at hb
  rw [div_div,div_div,div_div] at hb
  have he : h*π⁻¹*((h*((n:ℝ)+1))^2)⁻¹*A = A/(π*h*((n:ℝ)+1)^2) := by
    rw [mul_pow]
    field_simp
  rw [he]
  exact le_sub_iff_add_le.mp hb

lemma discrete_step (hd : d.Fits W) (he : e.Fits V) (hh : 0 < h) (hn : 0 < n) :
    discrete p d e h n ≤ discrete p d e h (n+1) := by
  let y := h*((n:ℝ)+1)
  have hy : 0 < y := by unfold y; positivity
  have ha := amp_decreases p hd he (x := h*n) (y := y) (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hh.le) 2)
  have hb := (correction hh hn (amp_nn p d e y)).trans
    (div_le_div_of_nonneg_right ha (by positivity : 0 ≤ π*h*n))
  have ht := term_lower p d e hh hy
  rw [discrete,discrete,gridSum,gridSum,Finset.sum_range_succ,Nat.cast_succ]
  unfold y at ht hb
  linarith only [hb,ht]

theorem discrete_mono (hd : d.Fits W) (he : e.Fits V) (hh : 0 < h) (hn : 0 < n)
    (hle : n ≤ N) : discrete p d e h n ≤ discrete p d e h N := by
  induction N, hle using Nat.le_induction with
  | base => exact le_rfl
  | succ i hi ih => exact ih.trans (discrete_step p hd he hh (hn.trans_le hi))

end Sampling

end Subthree.Marginal.Extreme
