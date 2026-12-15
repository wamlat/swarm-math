import Subthree.HeightSlope

/-! The weighted level difference is smooth even at scale zero. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Shape
variable {z : ℂ} {a b c d t u v w : ℝ}

def gap (z : ℂ) (t c : ℝ) :=
  -Real.log (D z c)/2 - c*z.re - t*c^2

lemma gap_zero (z : ℂ) (t : ℝ) : gap z t 0 = 0 := by simp [gap,D]

lemma gap_eq (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) (t : ℝ) :
    gap z t c = c^2*((H z c).re - t) := by
  by_cases hn : c = 0
  · simp [hn,gap_zero]
  have he : D z c = ‖den z c‖^2 := by
    rw [D,← Complex.normSq_eq_norm_sq,Complex.normSq_apply,rd,iden]
    ring
  rw [gap,he,Real.log_pow,H_re_nonzero hz hc hn]
  push_cast
  field_simp

lemma D_deriv (z : ℂ) (c : ℝ) :
    HasDerivAt (D z) (2*(c*Q z-z.re)) c := by
  have h := hasDerivAt_id' c
  convert (((h.mul_const z.re).const_sub 1).pow 2).add ((h.mul_const z.im).pow 2) using 1
  · rfl
  unfold Q
  ring

lemma derivative (hz : z.re ∈ Ico (0:ℝ) 1) (t : ℝ) (hc : c ≤ 1) :
    HasDerivAt (gap z t) (c*poly z t c / D z c) c := by
  have hp := D_pos hz hc
  have h := hasDerivAt_id' c
  have he := ((((D_deriv z c).log hp.ne').neg.div_const 2).sub (h.mul_const z.re)).sub
    ((h.pow 2).const_mul t)
  convert he using 1
  · rfl
  field_simp
  unfold poly D Q
  ring

lemma slope (hz : z.re ∈ Ico (0:ℝ) 1) (t : ℝ) (ha : 0 ≤ a) (hab : a < b)
    (hb : b ≤ 1) : ∃ v ∈ Ioo a b, poly z t v =
      (gap z t b - gap z t a) * (D z v / (v*(b-a))) := by
  obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (gap z t) (fun v => v*poly z t v / D z v)
    hab (fun v hv => (derivative hz t (hv.2.trans hb)).continuousAt.continuousWithinAt)
      (fun v hv => derivative hz t (hv.2.le.trans hb))
  have hp := D_pos hz (hv.2.le.trans hb)
  have hq := ha.trans_lt hv.1
  have hr := sub_pos.mpr hab
  refine ⟨v,hv,?_⟩
  field_simp at he ⊢
  linarith only [he]

end Shape

end Cells

end Sampling

end Subthree.Marginal.Extreme
