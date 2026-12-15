import Subthree.DerivativePoly

/-! Error propagation from one midpoint cumulant to all three
numerators. Only the absolute error of the cumulant enters. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

namespace Vertex

namespace Curve

namespace Numerator

variable {z w : ℂ} {u ε : ℝ}

lemma diff_bound (h : ‖w-H z u‖ ≤ ε) : ‖H z u-z^2/2‖ ≤ ‖diff z w‖/2 + ε := by
  rw [show H z u-z^2/2 = diff z w/2 - (w-H z u) by unfold diff; ring]
  apply (norm_sub_le _ _).trans
  rw [norm_div,Complex.norm_ofNat]
  exact add_le_add le_rfl h

lemma first_id (hd : Kernel.den z u ≠ 0) (hu : 0 < u) (w : ℂ) :
    (u:ℂ)*Cells.first z u = one z w u/Kernel.den z u + 2*(w-H z u) := by
  have hh := Complex.ofReal_ne_zero.mpr hu.ne'
  unfold Cells.first one
  field_simp
  ring

lemma second_id (hd : Kernel.den z u ≠ 0) (hu : 0 < u) (w : ℂ) :
    (2*(u:ℂ)^2)*second z u = two z w u/Kernel.den z u^2 - 6*(w-H z u) := by
  have hh := Complex.ofReal_ne_zero.mpr hu.ne'
  unfold second Cells.first two one
  field_simp
  ring

lemma first_bound (hd : Kernel.den z u ≠ 0) (hu : 0 < u) (h : ‖w-H z u‖ ≤ ε) :
    u*‖Cells.first z u‖ ≤ ‖one z w u‖/‖Kernel.den z u‖ + 2*ε := by
  have he := congrArg norm (first_id hd hu w)
  rw [norm_mul,Complex.norm_of_nonneg hu.le] at he
  apply he.le.trans
  apply (norm_add_le _ _).trans
  rw [norm_div,norm_mul,Complex.norm_ofNat]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num))

lemma second_bound (hd : Kernel.den z u ≠ 0) (hu : 0 < u) (h : ‖w-H z u‖ ≤ ε) :
    2*u^2*‖second z u‖ ≤ ‖two z w u‖/‖Kernel.den z u‖^2 + 6*ε := by
  have he := congrArg norm (second_id hd hu w)
  rw [norm_mul,norm_mul,norm_pow,Complex.norm_ofNat,Complex.norm_of_nonneg hu.le] at he
  apply he.le.trans
  apply (norm_sub_le _ _).trans
  rw [norm_div,norm_pow,norm_mul,Complex.norm_ofNat]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by norm_num))

end Numerator

end Curve

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
