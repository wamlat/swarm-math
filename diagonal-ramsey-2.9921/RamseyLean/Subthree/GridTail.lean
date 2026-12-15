import Subthree.SampleTerm

/-! Truncation controlled by the last retained amplitude. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

open Kernel

def tailCost (p : Form) (d e : Data) (h : ℝ) (N : ℕ) :=
  exp p.offset * amplitude p d e (h*N) / (2*π*h)

variable (p : Form) {d e : Data} {W V h : ℝ} {N n : ℕ}

lemma amp_nn (d e : Data) (x : ℝ) : 0 ≤ amplitude p d e x := by unfold amplitude; positivity

lemma tail_nn (d e : Data) (hh : 0 < h) (N : ℕ) : 0 ≤ tailCost p d e h N :=
  div_nonneg (mul_nonneg (exp_pos _).le (amp_nn p d e _)) (by positivity)

lemma amp_decreases (hd : d.Fits W) (he : e.Fits V) {x y : ℝ} (hxy : x^2 ≤ y^2) :
    amplitude p d e y ≤ amplitude p d e x :=
  mul_le_mul (hd.decreasing p.hs hxy) (he.decreasing p.ht hxy) (norm_nonneg _) (norm_nonneg _)

lemma sample_tail (hd : d.Fits W) (he : e.Fits V) (hh : 0 < h)
    (hn : N ≤ n) (i : ℤ) (hi : (i:ℝ)^2 = ((n:ℝ)+1)^2) :
    ‖sample (dilate h (density p d e)) i‖ ≤ tailCost p d e h N / ((n:ℝ)+1)^2 := by
  have ht : (h*N)^2 ≤ (h*(i:ℝ))^2 := by
    rw [mul_pow,mul_pow,hi]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) (by linarith [(Nat.cast_le (α := ℝ)).mpr hn]) 2) (sq_nonneg _)
  have hp : h*(i:ℝ) ≠ 0 := by
    apply mul_ne_zero hh.ne'
    intro ha
    rw [ha,zero_pow (by decide)] at hi
    exact (by positivity : 0 < ((n:ℝ)+1)^2).ne hi
  rw [sample_norm _ _ _ hh]
  have hw := weight_pos (h*i)
  apply (mul_le_mul (le_refl _) (amp_decreases p hd he ht) (amp_nn p _ _ _) (by positivity)).trans
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (weight_le hp)
      (by positivity : 0 ≤ (2*π)⁻¹)) (exp_pos _).le) hh.le) (amp_nn p _ _ _)).trans_eq
  rw [tailCost,mul_pow,hi]
  field_simp

lemma both_tails (hd : d.Fits W) (he : e.Fits V) (hh : 0 < h) (hn : N ≤ n) :
    ‖positive (sample (dilate h (density p d e))) n‖ ≤ tailCost p d e h N / ((n:ℝ)+1)^2 ∧
    ‖negative (sample (dilate h (density p d e))) n‖ ≤ tailCost p d e h N / ((n:ℝ)+1)^2 :=
  ⟨sample_tail p hd he hh hn _ (by push_cast; rfl),sample_tail p hd he hh hn _
    (by push_cast; rw [neg_sq])⟩


end Sampling

end Subthree.Marginal.Extreme
