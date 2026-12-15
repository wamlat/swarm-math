import Subthree.FixedFrequency

/-! Compare the computed exponential with the intended complex
denominator, clearing both fixed-point denominators exactly. -/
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

def miss (f : Freq) (c : ℕ) (p : Point) :=
  delta (p.r*D+c*f.r) (center*D+D^2) + delta (p.i*D+c*f.i) (center*D)

lemma miss_re (f : Freq) (c : ℕ) (p : Point) :
    |(p.v - Kernel.den f.z (val c)).re| =
      (delta (p.r*D+c*f.r) (center*D+D^2):ℝ)/(D:ℝ)^2 := by
  have hd := D_pos
  rw [← distance,Complex.sub_re,Point.re,rd,Freq.re,read,val,val,← abs_of_pos
    (sq_pos_of_pos hd),← abs_div]
  push_cast
  congr 1
  field_simp
  ring

lemma miss_im (f : Freq) (c : ℕ) (p : Point) :
    |(p.v - Kernel.den f.z (val c)).im| =
      (delta (p.i*D+c*f.i) (center*D):ℝ)/(D:ℝ)^2 := by
  have hd := D_pos
  rw [← distance,Complex.sub_im,Point.im,iden,Freq.im,read,val,val,← abs_of_pos
    (sq_pos_of_pos hd),← abs_div]
  push_cast
  congr 1
  field_simp
  ring

lemma miss_bound {f : Freq} {c : ℕ} {p : Point} (h : miss f c p ≤ 100000000*D) :
    ‖p.v - Kernel.den f.z (val c)‖ ≤ 100000000/(D:ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [miss_re,miss_im,← add_div,← Nat.cast_add]
  apply (div_le_div_of_nonneg_right (a := (miss f c p:ℝ))
    (by exact_mod_cast h : (miss f c p:ℝ) ≤ 100000000*D) (sq_nonneg (D:ℝ))).trans_eq
  have hd := D_pos
  field_simp

structure Ticket where
  x : ℕ
  y : ℕ

def Ticket.w (t : Ticket) := conj (arg t.x t.y)
def Ticket.p (t : Ticket) := (localExp t.x t.y).reflect
def Ticket.ok (t : Ticket) (f : Freq) (c : ℕ) :=
  decide (t.y ≤ 2*D) && decide (miss f c t.p ≤ 100000000*D)

lemma Ticket.w_re (t : Ticket) : t.w.re = shift t.x := by simp [w,arg]
lemma Ticket.w_im (t : Ticket) : t.w.im = -val t.y := by simp [w,arg]

lemma Ticket.exact {t : Ticket} (hy : t.y ≤ 2*D) :
    ‖Complex.exp t.w - t.p.v‖ ≤ 53000002/(D:ℝ) := by
  rw [w,p,Complex.exp_conj,Point.v_reflect (local_fits t.x hy),← map_sub,RCLike.norm_conj]
  exact local_bound _ hy

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
