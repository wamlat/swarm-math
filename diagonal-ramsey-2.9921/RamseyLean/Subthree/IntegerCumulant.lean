import Subthree.SignedFraction

/-! Explicit numerator formulas for the Gaussian and logarithmic
terms. Both formulas use the same signed coordinate interface. -/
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

def Freq.gauss (f : Freq) : PairQ :=
  ⟨⟨f.r^2,f.i^2,2*D^2⟩,⟨f.r*f.i,0,D^2⟩⟩

def Ticket.raw (t : Ticket) (f : Freq) (c : ℕ) : PairQ :=
  ⟨⟨32*t.x*D,8*D^2+c*f.r,c^2⟩,⟨t.y*D,c*f.i,c^2⟩⟩

lemma gauss_eq (f : Freq) : f.gauss.value = H f.z 0 := by
  rw [H_zero]
  have hd := D_pos
  apply Complex.ext
  · rw [sq,Complex.div_ofNat_re,Complex.mul_re,f.re,f.im]
    simp only [PairQ.value,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
      neg_zero,add_zero,Freq.gauss,Fraction.v,val]
    push_cast
    field_simp
  rw [sq,Complex.div_ofNat_im,Complex.mul_im,f.re,f.im]
  simp only [PairQ.value,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,
    zero_add,Freq.gauss,Fraction.v,val]
  push_cast
  field_simp
  ring

lemma raw_eq (t : Ticket) (f : Freq) {c : ℕ} (hc : scaleOK c = true) :
    (t.raw f c).value = estimate f.z (val c) t.w := by
  have hd := D_pos
  have hp := scale_pos hc
  have hn : (c:ℝ) ≠ 0 := by
    intro he
    rw [val,he,zero_div] at hp
    exact lt_irrefl _ hp
  rw [estimate,ite_eq_right hp.ne',← Complex.ofReal_pow]
  apply Complex.ext
  · rw [Complex.div_ofReal_re,Complex.sub_re,Complex.neg_re,t.w_re,Complex.re_ofReal_mul,f.re]
    simp only [PairQ.value,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
      neg_zero,add_zero,Ticket.raw,Fraction.v,shift,val]
    push_cast
    field_simp
    ring
  rw [Complex.div_ofReal_im,Complex.sub_im,Complex.neg_im,t.w_im,Complex.im_ofReal_mul,f.im]
  simp only [PairQ.value,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,
    zero_add,Ticket.raw,Fraction.v,val]
  push_cast
  field_simp

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
