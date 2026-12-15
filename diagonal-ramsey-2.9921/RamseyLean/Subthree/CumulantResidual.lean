import Subthree.LogResidual

/-! Propagation of the logarithm error to a nonzero cumulant
scale. The zero scale uses the exact Gaussian identity. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

def estimate (z : ℂ) (c : ℝ) (w : ℂ) :=
  if c = 0 then z^2/2 else (-w-(c:ℂ)*z)/(c:ℂ)^2

variable {z w u : ℂ} {c δ ε : ℝ}

lemma den_lb (hz : z.re ∈ Icc (0:ℝ) (7/8)) (hc : c ∈ Icc (0:ℝ) 1) :
    1/8 ≤ (den z c).re := by
  rw [rd]
  linarith only [(mul_le_of_le_one_left hz.1 hc.2).trans hz.2]

lemma estimate_exact (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    estimate z c (Complex.log (den z c)) = H z c := by
  rw [estimate]
  split
  · rename_i he
    rw [he,H_zero]
  rename_i he
  exact (H_log hz hc he).symm

lemma estimate_error (hz : z.re ∈ Icc (0:ℝ) (7/8)) (hc : c ∈ Icc (0:ℝ) 1)
    (hw : |w.im| ≤ 2) (hδ : ‖Complex.exp w-u‖ ≤ δ) (hu : ‖u-den z c‖ ≤ ε)
    (he : δ+ε ≤ 1/16) :
    ‖estimate z c w - H z c‖ ≤ 16*(δ+ε)/c^2 := by
  rw [← estimate_exact ⟨hz.1,hz.2.trans_lt (by norm_num)⟩ hc]
  have hh := log_bound (den_lb hz hc) hw ((norm_sub_le_norm_sub_add_norm_sub _ u _).trans
    (add_le_add hδ hu)) he
  by_cases hn : c = 0
  · simp [hn,estimate]
  rw [estimate,estimate,ite_eq_right hn,ite_eq_right hn,← sub_div,
    sub_sub_sub_cancel_right,neg_sub_neg,norm_div,norm_pow,Complex.norm_real,
    Real.norm_of_nonneg hc.1]
  exact div_le_div_of_nonneg_right hh (sq_nonneg _)

lemma mass_lip (z : ℂ) (a b : ℝ) (hb : 0 ≤ b) (he : ‖w-u‖ ≤ ε) :
    ‖((a:ℂ)*H z 0 + (b:ℂ)*w) - ((a:ℂ)*H z 0 + (b:ℂ)*u)‖ ≤ b*ε := by
  rw [add_sub_add_left_eq_sub,← mul_sub,norm_mul,Complex.norm_real,Real.norm_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left he hb

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
