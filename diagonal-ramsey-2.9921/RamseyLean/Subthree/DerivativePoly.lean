import Subthree.RawScale

/-! Clearing the denominators allows the midpoint formulas for both
divided differences to use the same integer arithmetic. -/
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

def diff (z w : ℂ) := 2*w-z^2
def one (z w : ℂ) (t : ℝ) := z^2-2*w*Kernel.den z t
def two (z w : ℂ) (t : ℝ) := (t:ℂ)*z^3-3*Kernel.den z t*one z w t

def square (f : Freq) := (axis f).times (axis f)
def difference (f : Freq) (p : Point) := ((offset p).scale (2*D)).minus (square f)
def prim (f : Freq) (p : Point) (c : ℕ) :=
  ((square f).scale D).minus (((offset p).times (residual f c)).scale 2)
def bis (f : Freq) (p : Point) (c : ℕ) :=
  (((square f).times (axis f)).scale (c*D)).minus
    (((residual f c).times (prim f p c)).scale 3)

lemma square_v (f : Freq) : (square f).v = (D:ℂ)^2 * f.z^2 := by
  rw [square,Gaussian.times_v,axis_v]
  ring

lemma difference_v (f : Freq) (p : Point) :
    (difference f p).v = (D:ℂ)^2 * diff f.z p.v := by
  rw [difference,Gaussian.minus_v,Gaussian.scale_v,offset_v,square_v,diff]
  push_cast
  ring

lemma prim_v (f : Freq) (p : Point) (c : ℕ) :
    (prim f p c).v = (D:ℂ)^3 * one f.z p.v (val c) := by
  rw [prim,Gaussian.minus_v,Gaussian.scale_v,Gaussian.scale_v,square_v,
    Gaussian.times_v,offset_v,residual_v,one]
  push_cast
  ring

lemma bis_v (f : Freq) (p : Point) (c : ℕ) :
    (bis f p c).v = (D:ℂ)^5 * two f.z p.v (val c) := by
  rw [bis,Gaussian.minus_v,Gaussian.scale_v,Gaussian.scale_v,Gaussian.times_v,
    Gaussian.times_v,square_v,axis_v,residual_v,prim_v,two]
  have he : (c:ℂ) = (D:ℂ)*↑(val c) := by
    rw [val]
    push_cast
    exact (mul_div_cancel₀ _ (by exact_mod_cast (by decide : D ≠ 0) : (D:ℂ) ≠ 0)).symm
  push_cast
  rw [he]
  ring

end Numerator

end Curve

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
