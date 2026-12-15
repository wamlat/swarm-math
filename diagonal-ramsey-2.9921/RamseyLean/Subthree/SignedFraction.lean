import Subthree.LogTicket

/-! Rational differences represented by three natural numbers.
Check the usable range before any subtraction is truncated. -/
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

structure Fraction where
  a : ℕ
  b : ℕ
  r : ℕ

namespace Fraction
variable (q : Fraction)

def v := ((q.a:ℝ)-q.b)/q.r
def code := down (q.a*D) (q.b*D) q.r
def ok := decide (0 < q.r ∧ q.b ≤ 32768*q.r+q.a)

theorem error (h : q.ok = true) : |q.v - read q.code| ≤ 1/(D:ℝ) := by
  obtain ⟨hr,hu⟩ := (of_decide_eq_true h : 0 < q.r ∧ q.b ≤ 32768*q.r+q.a)
  have hp : 0 < (q.r:ℝ) := by exact_mod_cast hr
  have he : (q.b:ℝ) ≤ 32768*q.r+q.a := by exact_mod_cast hu
  have hv : -32768 ≤ q.v := (le_div_iff₀ hp).mpr (by linarith only [he])
  apply down_error hr hv
  rw [v,Nat.cast_mul,Nat.cast_mul]
  have hd := D_pos
  field_simp

end Fraction

structure PairQ where
  r : Fraction
  i : Fraction

namespace PairQ
variable (p : PairQ)

def value := (p.r.v:ℂ) + (p.i.v:ℂ)*Complex.I
def code : Point := ⟨p.r.code,p.i.code⟩
def ok := p.r.ok && p.i.ok

theorem error (h : p.ok = true) : ‖p.value-p.code.v‖ ≤ 2/(D:ℝ) := by
  rw [ok,Bool.and_eq_true] at h
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,Point.re,Point.im,
    show p.value.re = p.r.v by simp [value],
    show p.value.im = p.i.v by simp [value]]
  exact (add_le_add (p.r.error h.1) (p.i.error h.2)).trans_eq (by ring)

end PairQ

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
