import Subthree.GridSum

/-! The error term depends only on the row and variance caps. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

open Kernel

def surcharge (p : Form) (W V h : ℝ) :=
  (2*exp (major p W V (-theta)) + 2*exp (major p W V theta)) /
    (exp (2*π*(theta/h))-1)

variable (p : Form) {d e : Data} {W V h : ℝ} {N : ℕ}

lemma leak (hd : d.Fits W) (he : e.Fits V) (hh : 0 < h) :
    leakage (dilate h (density p d e)) (theta/h) ≤ surcharge p W V h := by
  rw [leakage,surcharge,← neg_div,dilate_mass hh,dilate_mass hh]
  have hp : 0 < theta := theta_pos
  exact div_le_div_of_nonneg_right
    (add_le_add (tight_mass p hd he (by rw [abs_neg,abs_of_pos hp]))
      (tight_mass p hd he (by rw [abs_of_pos hp])))
    (sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity)))

theorem grid_lower (hd : d.Fits W) (he : e.Fits V)
    (hh : h ∈ Ioc (0:ℝ) 1) (hn : 0 < N) :
    exp p.offset * discrete p d e h N - surcharge p W V h ≤
      objective p 0 (two d.a d.b d.c) (two e.a e.b e.c) := by
  have ht : |theta| < 1/2 := (abs_of_pos theta_pos).trans_lt theta_lt
  have hl := (density_band p hd he (show |-theta| < 1/2 by rwa [abs_neg])).scaled hh
  rw [neg_div] at hl
  have hr := (density_band p hd he ht).scaled hh
  have hs := finite_rule (div_pos theta_pos hh.1) hl hr hn (tail_nn p d e hh.1 N)
    (fun _ hx => (both_tails p hd he hh.1 hx).1) (fun _ hx => (both_tails p hd he hh.1 hx).2)
  rw [dilate_int hh.1,density_objective p hd he,discrete_eq] at hs
  exact (sub_le_sub_left (leak p hd he hh.1) _).trans hs


end Sampling

end Subthree.Marginal.Extreme
