import Subthree.CumulantTable

/-! Analytic bounds shared by all vertices. We allow variance up
to five for the paired rows and up to one for the longer grid. -/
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

structure Domain (z : ℂ) (a b : ℕ) : Prop where
  low : 1/2 ≤ z.re
  high : z.re ≤ 7/8
  size : ‖z‖ ≤ 256
  mass : val a + val b ≤ 5
  either : z.re ≤ 3/4 ∨ val a + val b ≤ 1

namespace Domain

variable {z : ℂ} {a b : ℕ} {c : ℝ} (h : Domain z a b)
include h

lemma strip : z.re ∈ Ico (0:ℝ) 1 := ⟨by linarith [h.low],by linarith [h.high]⟩

lemma norm (hc : c ∈ Icc (0:ℝ) 1) : ‖H z c‖ ≤ 524288 := by
  apply (H_norm h.strip hc).trans
  rw [div_le_iff₀ (sub_pos.mpr h.strip.2)]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) h.size 2,h.high]

lemma height_cap : (val a+val b)*height z.re ≤ 9/2 := by
  have hn := height_nn h.strip
  have hl : Real.log 2 ≤ 7/10 := by linarith [Real.log_two_lt_d9]
  rcases h.either with hx|hx
  · apply (mul_le_mul_of_nonneg_right h.mass hn).trans
    have hh := Real.log_le_log (by positivity : (0:ℝ)<(2^2)⁻¹)
      (show ((2:ℝ)^2)⁻¹ ≤ 1-z.re by linarith)
    rw [Real.log_inv,Real.log_pow,Nat.cast_ofNat] at hh
    unfold height
    linarith only [hl,hh,h.low]
  apply (mul_le_mul_of_nonneg_right hx hn).trans
  have hh := Real.log_le_log (by positivity : (0:ℝ)<(2^3)⁻¹)
    (show ((2:ℝ)^3)⁻¹ ≤ 1-z.re by linarith [h.high])
  rw [Real.log_inv,Real.log_pow,Nat.cast_ofNat] at hh
  unfold height
  linarith only [hl,hh,h.low]

lemma real (hc : c ∈ Icc (0:ℝ) 1) :
    (Data.cgf ⟨val a,val b,c⟩ z).re ≤ 9/2 := by
  apply le_trans _ h.height_cap
  rw [Data.cgf_re,add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (height_bound h.strip start) (val_pos _))
    (mul_le_mul_of_nonneg_left (height_bound h.strip hc) (val_pos _))

end Domain

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
