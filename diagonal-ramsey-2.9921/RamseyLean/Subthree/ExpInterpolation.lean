import Subthree.ExpSecant

/-! The linear terms cancel at the interpolation point. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

variable {z w u : ℂ} {M t A B : ℝ}

lemma chord_delta (ht : t ∈ Icc (0:ℝ) 1) (z w : ℂ) :
    ‖z - chord t z w‖ = t*‖w-z‖ ∧ ‖w - chord t z w‖ = (1-t)*‖w-z‖ := by
  constructor
  · rw [norm_sub_rev,chord_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg ht.1]
  rw [show w-chord t z w = ((1-t:ℝ):ℂ)*(w-z) by unfold chord; push_cast; ring,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (sub_nonneg.mpr ht.2)]

lemma cancel (t : ℝ) (z w : ℂ) :
    chord t ((1+(z-chord t z w))*Complex.exp (chord t z w))
      ((1+(w-chord t z w))*Complex.exp (chord t z w)) = Complex.exp (chord t z w) := by
  unfold chord
  push_cast
  ring

lemma chord_exp_error (ht : t ∈ Icc (0:ℝ) 1) (hz : exp z.re ≤ M) (hw : exp w.re ≤ M) :
    ‖chord t (Complex.exp z) (Complex.exp w) - Complex.exp (chord t z w)‖ ≤
      M*‖w-z‖^2/8 := by
  have he := chord_exp ht hz hw
  have hc := chord_error ht (exp_second he hz) (exp_second he hw)
  obtain ⟨ha,hb⟩ := chord_delta ht z w
  rw [cancel,ha,hb,blend] at hc
  apply hc.trans
  have hm := (exp_pos _).le.trans hz
  linarith only [mul_le_mul_of_nonneg_left (chord_quarter t)
    (mul_nonneg hm (sq_nonneg ‖w-z‖))]

theorem interp_exp (ht : t ∈ Icc (0:ℝ) 1) (hz : exp z.re ≤ M) (hw : exp w.re ≤ M)
    (hu : exp u.re ≤ M) (ha : ‖w-z‖ ≤ A) (hb : ‖u-chord t z w‖ ≤ B) :
    ‖Complex.exp u - chord t (Complex.exp z) (Complex.exp w)‖ ≤ M*(A^2/8+B) := by
  have hm := (exp_pos _).le.trans hz
  apply (norm_sub_le_norm_sub_add_norm_sub _ (Complex.exp (chord t z w)) _).trans
  have h₁ := (exp_lip (chord_exp ht hz hw) hu).trans (mul_le_mul_of_nonneg_left hb hm)
  have h₂ := (chord_exp_error ht hz hw).trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ha 2) hm)
    (by norm_num : (0:ℝ) ≤ 8))
  rw [norm_sub_rev (Complex.exp (chord t z w))]
  exact (add_le_add h₁ h₂).trans_eq (by ring)


end Cells

end Sampling

end Subthree.Marginal.Extreme
