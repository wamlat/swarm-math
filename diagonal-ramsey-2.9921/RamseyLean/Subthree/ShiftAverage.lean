import Subthree.ShiftPiece

/-! The first-variation shape follows from a translated curve and
an explicit integral identity for positive scales. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Turns

namespace Curve

def average (p : Curve) (x : ℝ) := ∫ t, p.piece x t ∂ray

variable {p : Curve} {l B C : ℝ}

theorem Growth.average_deriv (h : p.Growth l B) {x : ℝ} (hx : 0 < x) (hu : x < 1) :
    HasDerivAt p.average (p.result x) x := by
  have hi : Integrable (fun t => exp ((l-1)*t)) ray :=
    integrableOn_exp_mul_Ioi (sub_neg.mpr h.hi) 0
  rw [← p.integrate_derivative hx]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := p.piece) (F' := p.derivative) (μ := ray)
    (bound := fun t => 4*B*exp ((l-1)*t)/(x/2)^2)
    (Ioo_mem_nhds (half_lt_self hx) hu) (Eventually.of_forall p.piece_meas)
    (h.piece_int hx hu.le) (p.derivative_meas x)
    (on_ray.mono fun t ht y hy => h.derivative_bound hx hy.1 hy.2.le ht)
    ((hi.const_mul (4*B)).div_const _) (on_ray.mono fun t ht y hy =>
      p.piece_deriv ((half_pos hx).trans hy.1) ht)).2

theorem of_average {T : ℝ → ℝ} (hp : p.Behavior) (h : p.Growth l B)
    (hc : C ≤ 1) (ht : ContinuousOn T (Icc 0 C)) (h₀ : T 0 = p.e 0 / 2)
    (he : ∀ x ∈ Ioo (0:ℝ) C, T x = p.average x) : Nonempty (Shape T C) := by
  apply p.shape hc (neg_lt_neg h.hi) hp (h.good hp) ht _ h₀
  intro x hx
  apply (h.average_deriv hx.1 (hx.2.trans_le hc)).congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
  exact he y hy

end Curve

end Turns

end Subthree.Marginal.Extreme
