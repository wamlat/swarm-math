import Subthree.SignedRound

/-! An integer pair representing a complex number. -/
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

structure Point where
  r : ℕ
  i : ℕ

def Point.v (p : Point) : ℂ := (read p.r:ℂ) + (read p.i:ℂ)*Complex.I

def Point.Fits (p : Point) := p.r ≤ 2*center ∧ p.i ≤ 2*center

def localExp (x y : ℕ) : Point :=
  ⟨down (radial x*part y 0) (radial x*part y 2) den,
    down (radial x*part y 1) (radial x*part y 3) den⟩

lemma Point.re (p : Point) : p.v.re = read p.r := by simp [v]
lemma Point.im (p : Point) : p.v.im = read p.i := by simp [v]

lemma read_le {a : ℕ} (h : read a ≤ 32768) : a ≤ 2*center := by
  rw [read,div_le_iff₀ D_pos,← center_val] at h
  have he : (a:ℝ) ≤ 2*center := by linarith only [h]
  exact_mod_cast he

lemma Point.of_norm {p : Point} (h : ‖p.v‖ ≤ 32768) : p.Fits := by
  constructor
  · apply read_le
    rw [← Point.re]
    exact (le_abs_self _).trans ((Complex.abs_re_le_norm _).trans h)
  apply read_le
  rw [← Point.im]
  exact (le_abs_self _).trans ((Complex.abs_im_le_norm _).trans h)

variable {y : ℕ}

lemma local_round (x : ℕ) (hy : y ≤ 2*D) :
    ‖polar x y - (localExp x y).v‖ ≤ 2/(D:ℝ) := by
  have hr := (Complex.abs_re_le_norm _).trans (norm_approx x hy)
  have hi := (Complex.abs_im_le_norm _).trans (norm_approx x hy)
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  rw [Complex.sub_re,Complex.sub_im,Point.re,Point.im]
  have ha : -32768 ≤ (polar x y).re := by linarith only [(abs_le.mp hr).1]
  have hb : -32768 ≤ (polar x y).im := by linarith only [(abs_le.mp hi).1]
  have hu := down_error pos_den ha ((real_part x y).trans (decode_mul _ _ _ _))
  have hv := down_error pos_den hb ((imag_part x y).trans (decode_mul _ _ _ _))
  exact (add_le_add hu hv).trans_eq (by ring)

lemma local_fits (x : ℕ) (hy : y ≤ 2*D) : (localExp x y).Fits := by
  apply Point.of_norm
  apply (norm_le_norm_sub_add _ (polar x y)).trans
  rw [norm_sub_rev]
  apply (add_le_add (local_round x hy) (norm_approx x hy)).trans
  norm_num [D]

theorem local_bound (x : ℕ) (hy : y ≤ 2*D) :
    ‖Complex.exp (arg x y) - (localExp x y).v‖ ≤ 53000002/(D:ℝ) :=
  (norm_sub_le_norm_sub_add_norm_sub _ (polar x y) _).trans
    ((add_le_add (approx_error x hy) (local_round x hy)).trans_eq (by ring))

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
