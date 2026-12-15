import Subthree.LorentzWeight

/-! The analytic integrand associated to the two segment points. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

open Kernel

def exponent (p : Form) (d e : Data) (z : ℂ) :=
  d.cgf (axis p.s z) + e.cgf (axis p.t (-z)) +
    ((p.offset:ℂ) - (p.z:ℂ)*z*Complex.I)

def density (p : Form) (d e : Data) (z : ℂ) :=
  (((2*π)⁻¹:ℝ):ℂ)*lorentz z*Complex.exp (exponent p d e z)

def major (p : Form) (W V y : ℝ) :=
  W * height (realPart p.s y) + V * height (realPart p.t (-y)) + (p.offset+p.z*y)

def border (p : Form) (W V y : ℝ) := exp (major p W V y) / margin y

variable (p : Form) {d e : Data} {W V : ℝ} {z : ℂ}

lemma exponent_bound (hd : d.Fits W) (he : e.Fits V) (hz : |z.im| < 1/2) :
    (exponent p d e z).re ≤ major p W V z.im := by
  have hw : |(-z).im| < 1/2 := by simpa using hz
  have ha := hd.upper (axis_mem p.hs hz)
  have hb := he.upper (axis_mem p.ht hw)
  rw [axis_re] at ha
  rw [axis_re,Complex.neg_im] at hb
  rw [exponent,Complex.add_re,Complex.add_re,major,Complex.sub_re,Complex.mul_I_re,
    Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,Complex.ofReal_re]
  linarith only [ha,hb]

lemma density_diff (hd : d.Fits W) (he : e.Fits V) (hz : |z.im| < 1/2) :
    DifferentiableAt ℂ (density p d e) z := by
  have ha : DifferentiableAt ℂ (fun w => d.cgf (axis p.s w)) z :=
    (hd.diff (axis_mem p.hs hz)).comp z (by unfold axis; fun_prop)
  have hb : DifferentiableAt ℂ (fun w => e.cgf (axis p.t (-w))) z := by
    let f : ℂ → ℂ := fun w => axis p.t (-w)
    have hw : DifferentiableAt ℂ e.cgf (f z) :=
      he.diff (axis_mem p.ht (z := -z) (by simpa using hz))
    exact hw.comp z (show DifferentiableAt ℂ f z by unfold f axis; fun_prop)
  have hc : DifferentiableAt ℂ (exponent p d e) z :=
    (ha.add hb).add (by fun_prop)
  exact ((lorentz_diff hz).const_mul _).mul hc.cexp

lemma density_bound (hd : d.Fits W) (he : e.Fits V) (hz : |z.im| < 1/2) :
    ‖density p d e z‖ ≤ ((2*π)⁻¹ * border p W V z.im) * weight z.re := by
  rw [density,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg (by positivity),
    Complex.norm_exp]
  apply (mul_le_mul (mul_le_mul_of_nonneg_left (lorentz_bound hz) (by positivity : 0 ≤ (2*π)⁻¹))
    (exp_le_exp.mpr (exponent_bound p hd he hz)) (exp_pos _).le
    (mul_nonneg (by positivity) (mul_nonneg (inv_nonneg.mpr (margin_pos hz).le)
      (weight_pos _).le))).trans_eq
  unfold border
  ring

lemma density_real (d e : Data) (x : ℝ) :
    traceFn (density p d e) x =
      (((2*π)⁻¹ * weight x:ℝ):ℂ) * transform p 0
        (two d.a d.b d.c) (two e.a e.b e.c) x := by
  rw [traceFn,density,lorentz_real,exponent,axis_real,← Complex.ofReal_neg,axis_real,
    Data.cgf_eq,Data.cgf_eq,transform,phase]
  simp


end Sampling

end Subthree.Marginal.Extreme
