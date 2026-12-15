import Subthree.BoundaryMass

/-! Real-axis sample values. Separate the constant offset so that
the single and paired certificates can use the same formula. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

open Kernel

def phaseAt (z x : ℝ) := Complex.exp (-((z*x:ℝ):ℂ)*Complex.I)

def entry (p : Form) (d e : Data) (x : ℝ) :=
  phaseAt p.z x * d.atFreq p.s x * conj (e.atFreq p.t x)

def amplitude (p : Form) (d e : Data) (x : ℝ) := ‖d.atFreq p.s x‖ * ‖e.atFreq p.t x‖

def term (p : Form) (d e : Data) (h x : ℝ) :=
  (h * (2*π)⁻¹ * weight x) * (entry p d e x).re

variable (p : Form) (d e : Data)

lemma Data.neg (s x : ℝ) : d.atFreq s (-x) = conj (d.atFreq s x) := by
  rw [Data.atFreq,Data.atFreq,line_neg,← Complex.exp_conj]
  simp [Data.cgf,H_conj]

lemma phase_neg (z x : ℝ) : phaseAt z (-x) = conj (phaseAt z x) := by
  simp [phaseAt,← Complex.exp_conj]

lemma phase_norm (z x : ℝ) : ‖phaseAt z x‖ = 1 := by
  rw [phaseAt,← Complex.ofReal_neg]
  exact Complex.norm_exp_ofReal_mul_I _

lemma entry_conj (x : ℝ) : entry p d e (-x) = conj (entry p d e x) := by
  simp only [entry,phase_neg,Data.neg,map_mul]

lemma entry_norm (x : ℝ) : ‖entry p d e x‖ = amplitude p d e x := by
  rw [entry,norm_mul,norm_mul,phase_norm,one_mul,RCLike.norm_conj,amplitude]

lemma term_even (h x : ℝ) : term p d e h (-x) = term p d e h x := by
  rw [term,term,entry_conj,Complex.conj_re,weight_even]

lemma trace_entry (x : ℝ) :
    traceFn (density p d e) x =
      (((2*π)⁻¹ * weight x * exp p.offset:ℝ):ℂ) * entry p d e x := by
  rw [traceFn,density,lorentz_real,exponent,axis_real,← Complex.ofReal_neg,axis_real,
    entry,← Data.neg,Data.atFreq,Data.atFreq,phaseAt,Complex.ofReal_mul,Complex.ofReal_mul,
    Complex.ofReal_exp,Complex.exp_add,Complex.exp_add,sub_eq_add_neg,Complex.exp_add]
  push_cast
  rw [neg_mul]
  ring

lemma sample_real (h : ℝ) (i : ℤ) :
    (sample (dilate h (density p d e)) i).re = exp p.offset * term p d e h (h*i) := by
  have he : sample (dilate h (density p d e)) i =
      (h:ℂ)*traceFn (density p d e) (h*i) := by simp [sample,traceFn,dilate]
  rw [he,trace_entry]
  simp only [Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero,term]
  ring

lemma sample_norm {h : ℝ} (hh : 0 < h) (i : ℤ) :
    ‖sample (dilate h (density p d e)) i‖ =
      h*((2*π)⁻¹ * weight (h*i) * exp p.offset)*amplitude p d e (h*i) := by
  have he : sample (dilate h (density p d e)) i =
      (h:ℂ)*traceFn (density p d e) (h*i) := by simp [sample,traceFn,dilate]
  have hw := weight_pos (h*i)
  rw [he,trace_entry,norm_mul,norm_mul,entry_norm,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg hh.le,Real.norm_of_nonneg (by positivity)]
  ring


end Sampling

end Subthree.Marginal.Extreme
