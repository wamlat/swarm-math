import Subthree.VertexMix

/-! Exact integer numerators of the shifted real component and
the signed imaginary component of the combined exponent. -/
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

def offset (a b : ℕ) := (a+b)*center
def top (a b : ℕ) := 8*D^2 + offset a b
def used (a b : ℕ) (g u : Point) := a*g.r+b*u.r
def plus (a b : ℕ) (g u : Point) (q : Phase) := a*g.i+b*u.i+q.pos*D
def minus (a b : ℕ) (q : Phase) := offset a b+q.neg*D

def X (a b : ℕ) (g u : Point) := (top a b - used a b g u)/(32*D)
def Y (a b : ℕ) (g u : Point) (q : Phase) := delta (plus a b g u q) (minus a b q) / D
def flip (a b : ℕ) (g u : Point) (q : Phase) := decide (plus a b g u q < minus a b q)

lemma re_num (a b : ℕ) (g u : Point) (q : Phase) :
    8-(combined a b g u q).re = ((top a b:ℝ)-used a b g u)/(D:ℝ)^2 := by
  have hd := D_pos
  rw [combined,Complex.add_re,Complex.add_re,Complex.mul_I_re,Complex.ofReal_im,
    Complex.re_ofReal_mul,Complex.re_ofReal_mul,g.re,u.re,read,read,val,val,top,used,offset]
  push_cast
  field_simp
  ring

lemma im_num (a b : ℕ) (g u : Point) (q : Phase) :
    (combined a b g u q).im = ((plus a b g u q:ℝ)-minus a b q)/(D:ℝ)^2 := by
  have hd := D_pos
  rw [combined,Complex.add_im,Complex.add_im,Complex.mul_I_im,Complex.ofReal_re,
    Complex.im_ofReal_mul,Complex.im_ofReal_mul,g.im,u.im,read,read,val,val,Phase.v,
    plus,minus,offset]
  push_cast
  field_simp
  ring

lemma scaled_floor (p k : ℕ) (hk : 0 < k) :
    |(p:ℝ)/(D:ℝ)^2 - (k:ℝ)*val (p/(k*D))| ≤ (k:ℝ)/D := by
  have hd := D_pos
  have hp : 0 < (k:ℝ) := by exact_mod_cast hk
  have ht : 0 < D := by exact_mod_cast D_pos
  have he : (p:ℝ)/(D:ℝ)^2 - (k:ℝ)*val (p/(k*D)) =
      ((p:ℝ)/((k*D:ℕ):ℝ)-((p/(k*D):ℕ):ℝ))*((k:ℝ)/D) := by
    rw [val,Nat.cast_mul]
    field_simp
  rw [he,abs_mul,abs_of_pos (div_pos hp hd)]
  exact mul_le_of_le_one_left (div_nonneg hp.le hd.le) (floor_val _ _ (Nat.mul_pos hk ht))

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
