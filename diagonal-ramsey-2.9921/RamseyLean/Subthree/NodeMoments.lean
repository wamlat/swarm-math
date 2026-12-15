import Subthree.NodeDerivative

/-! The midpoint rule uses just one logarithm, then rational recurrences. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

variable {z : ℂ} {c : ℝ}

lemma repeat_int (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) (n : ℕ) :
    IntervalIntegrable (fun v => z*product z (List.replicate n c) v) volume 0 1 := by
  apply product_int hz
  intro a ha
  obtain ⟨_,rfl⟩ := List.mem_replicate.mp ha
  exact hc

lemma recurrence (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) (n : ℕ) :
    ((n:ℂ)+2)*mixed z (List.replicate (n+1) c) +
      (((n:ℂ)+1)*c)*mixed z (List.replicate (n+2) c) =
      z*(z / den z c)^(n+1) := by
  have ha := (repeat_int hz hc (n+1)).const_mul ((n:ℂ)+2)
  have hb := (repeat_int hz hc (n+2)).const_mul (((n:ℂ)+1)*c)
  have hd := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v hv => boundary_deriv hz hc (v := v) (by rwa [Set.uIcc_of_le zero_le_one] at hv) n)
    (ha.add hb)
  rw [intervalIntegral.integral_add ha hb,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul (((n:ℂ)+1)*c)] at hd
  simpa only [mixed,boundary,node,Complex.ofReal_one,one_mul,Complex.ofReal_zero,zero_mul,
    mul_zero,sub_zero] using hd

def first (z : ℂ) (c : ℝ) := (z^2 / den z c - 2*H z c) / (c:ℂ)
def second (z : ℂ) (c : ℝ) := (z^3 / den z c^2 - 3*first z c) / (2*(c:ℂ))

lemma first_eq (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) (hn : 0 < c) :
    mixed z [c,c] = first z c := by
  have he := recurrence hz hc 0
  norm_num [List.replicate,mixed_one] at he
  rw [first,eq_div_iff (Complex.ofReal_ne_zero.mpr hn.ne')]
  linear_combination he

lemma second_eq (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) (hn : 0 < c) :
    mixed z [c,c,c] = second z c := by
  have he := recurrence hz hc 1
  norm_num [List.replicate,first_eq hz hc hn] at he
  rw [second,eq_div_iff (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hn.ne'))]
  linear_combination he


end Cells

end Sampling

end Subthree.Marginal.Extreme
