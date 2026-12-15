import Subthree.PatchCap

/-! Exact complex arithmetic using differences of natural numbers.
Only the final norm bounds require integer division. -/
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

structure Diff where
  p : ℕ
  n : ℕ

namespace Diff
variable (a b : Diff)

def r := (a.p:ℝ) - a.n
def v := (a.r:ℂ)
def size := delta a.p a.n

def plus : Diff := ⟨a.p+b.p,a.n+b.n⟩
def minus : Diff := ⟨a.p+b.n,a.n+b.p⟩
def times : Diff := ⟨a.p*b.p+a.n*b.n,a.p*b.n+a.n*b.p⟩
def scale (k : ℕ) : Diff := ⟨k*a.p,k*a.n⟩

lemma abs_eq : |a.r| = (a.size:ℝ) := distance a.p a.n
lemma plus_v : (a.plus b).v = a.v+b.v := by
  simp only [plus,v,r,Nat.cast_add,Complex.ofReal_add,Complex.ofReal_sub]
  ring
lemma minus_v : (a.minus b).v = a.v-b.v := by
  simp only [minus,v,r,Nat.cast_add,Complex.ofReal_add,Complex.ofReal_sub]
  ring
lemma times_v : (a.times b).v = a.v*b.v := by
  simp only [times,v,r,Nat.cast_add,Nat.cast_mul,Complex.ofReal_add,Complex.ofReal_sub,
    Complex.ofReal_mul]
  ring
lemma scale_v (k : ℕ) : (a.scale k).v = (k:ℂ)*a.v := by
  simp only [scale,v,r,Nat.cast_mul,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

end Diff

structure Gaussian where
  x : Diff
  y : Diff

namespace Gaussian
variable (a b : Gaussian)

def v := a.x.v + a.y.v*Complex.I
def minus : Gaussian := ⟨a.x.minus b.x,a.y.minus b.y⟩
def scale (k : ℕ) : Gaussian := ⟨a.x.scale k,a.y.scale k⟩
def times : Gaussian :=
  ⟨(a.x.times b.x).minus (a.y.times b.y),(a.x.times b.y).plus (a.y.times b.x)⟩

lemma minus_v : (a.minus b).v = a.v-b.v := by
  simp only [v,minus,Diff.minus_v]
  ring

lemma scale_v (k : ℕ) : (a.scale k).v = (k:ℂ)*a.v := by
  simp only [v,scale,Diff.scale_v]
  ring

lemma times_v : (a.times b).v = a.v*b.v := by
  simp only [v,times,Diff.times_v,Diff.minus_v,Diff.plus_v]
  linear_combination -a.y.v*b.y.v * Complex.I_sq

def upper := Root.hi a.x.size a.y.size
def lower := Root.lo a.x.size a.y.size

lemma re : |a.v.re| = (a.x.size:ℝ)/1 := by simp [v,Diff.v,Diff.abs_eq]
lemma im : |a.v.im| = (a.y.size:ℝ)/1 := by simp [v,Diff.v,Diff.abs_eq]
lemma upper_ok : ‖a.v‖ ≤ (a.upper:ℝ) := by
  simpa only [div_one,upper] using Root.upper zero_lt_one a.re a.im
lemma lower_ok : (a.lower:ℝ) ≤ ‖a.v‖ := by
  simpa only [div_one,lower] using Root.lower zero_lt_one a.re a.im

end Gaussian

end Curve

end Vertex

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
