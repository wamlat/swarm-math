import Subthree.ScaleMonotone

/-! The segment data and the full complex extension of their
cumulants. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

open Kernel

structure Data where
  a : ℝ
  b : ℝ
  c : ℝ

structure Data.Fits (d : Data) (W : ℝ) : Prop where
  ha : 0 ≤ d.a
  hb : 0 ≤ d.b
  hc : d.c ∈ Icc (0:ℝ) 1
  le : d.a+d.b ≤ W

lemma fits_segment {r : Range} {a b c : ℝ} (hr : r.C ≤ 1) (he : r.L ≤ r.W)
    (h : Segment r a b c) : Data.Fits ⟨a,b,c⟩ r.W := by
  obtain ⟨ha,hb,hc,h⟩ := h
  refine ⟨ha,hb,limit_range hr hc,?_⟩
  rcases h with ⟨rfl,h⟩|h
  · simpa using h.2
  exact h.trans_le he

def axis (s : ℝ) (z : ℂ) := (base s:ℂ) + ((1-s:ℝ):ℂ)*z*Complex.I
def realPart (s y : ℝ) := base s - (1-s)*y

lemma axis_real (s x : ℝ) : axis s (x:ℂ) = Kernel.line s x := by
  rw [axis,Kernel.line,Complex.ofReal_mul]

lemma axis_re (s : ℝ) (z : ℂ) : (axis s z).re = realPart s z.im := by
  simp [axis,realPart,sub_eq_add_neg]

lemma realPart_mem {s y : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (hy : |y| < 1/2) :
    realPart s y ∈ Ioo (0:ℝ) 1 := by
  have hx := sub_pos.mpr hs.2
  obtain ⟨hl,hr⟩ := abs_lt.mp hy
  unfold realPart base
  exact ⟨by linarith only [mul_lt_mul_of_pos_left hr hx,hs.1],
    by linarith only [mul_lt_mul_of_pos_left hl hx]⟩

lemma axis_mem {s : ℝ} {z : ℂ} (hs : s ∈ Ico (0:ℝ) 1) (hz : |z.im| < 1/2) :
    axis s z ∈ stripSet := by
  change (axis s z).re ∈ Ioo (0:ℝ) 1
  rw [axis_re]
  exact realPart_mem hs hz

def Data.cgf (d : Data) (z : ℂ) := (d.a:ℂ)*H z 0 + (d.b:ℂ)*H z d.c
def Data.atFreq (d : Data) (s x : ℝ) := Complex.exp (d.cgf (Kernel.line s x))

lemma Data.cgf_eq (d : Data) (s x : ℝ) :
    d.cgf (Kernel.line s x) = K (two d.a d.b d.c) s x := by
  apply Complex.ext <;> simp [cgf,K,two]

lemma Data.cgf_re (d : Data) (z : ℂ) :
    (d.cgf z).re = d.a*(H z 0).re + d.b*(H z d.c).re := by simp [cgf]

variable {d : Data} {W s : ℝ}

lemma Data.Fits.upper (h : d.Fits W) {z : ℂ} (hz : z ∈ stripSet) :
    (d.cgf z).re ≤ W * height z.re := by
  rw [cgf_re]
  apply le_trans _ (mul_le_mul_of_nonneg_right h.le (height_nn (in_strip hz)))
  rw [add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left (height_bound (in_strip hz) ⟨le_rfl,zero_le_one⟩) h.ha)
    (mul_le_mul_of_nonneg_left (height_bound (in_strip hz) h.hc) h.hb)

lemma Data.Fits.diff (h : d.Fits W) {z : ℂ} (hz : z ∈ stripSet) :
    DifferentiableAt ℂ d.cgf z := by
  have hd {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1) :=
    (H_diff hc).differentiableAt (open_strip.mem_nhds hz)
  exact ((hd ⟨le_rfl,zero_le_one⟩).const_mul _).add ((hd h.hc).const_mul _)

lemma Data.Fits.decreasing (h : d.Fits W) (hs : s ∈ Ico (0:ℝ) 1) {x y : ℝ} (hxy : x^2 ≤ y^2) :
    ‖d.atFreq s y‖ ≤ ‖d.atFreq s x‖ := by
  rw [atFreq,atFreq,Complex.norm_exp,Complex.norm_exp,Real.exp_le_exp,cgf_re,cgf_re]
  have he : (Kernel.line s y).re = (Kernel.line s x).re := by rw [line_re,line_re]
  have hm : (Kernel.line s x).im^2 ≤ (Kernel.line s y).im^2 := by
    rw [line_im,line_im,mul_pow,mul_pow]
    exact mul_le_mul_of_nonneg_left hxy (sq_nonneg _)
  exact add_le_add (mul_le_mul_of_nonneg_left
    (H_vertical (strip hs y) ⟨le_rfl,zero_le_one⟩ he hm) h.ha)
    (mul_le_mul_of_nonneg_left (H_vertical (strip hs y) h.hc he hm) h.hb)


end Sampling

end Subthree.Marginal.Extreme
