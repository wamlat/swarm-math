import Subthree.GammaKernel
import Subthree.ExtremeBridge

/-! One universal sign condition applies to all orientations. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

open Kernel

theorem GammaOrder.third (h : GammaOrder) (p : Form) {r q : Range}
    (hr : r.C ≤ 1) (hq : q.C ≤ 1) : Kernel.Ordered p r q := by
  intro n x hx y hy
  have hs := signal p hr hq (control_act hx) (control_act hy) (damping_pos n)
  obtain ⟨a,D,z,l,hd,hl,he⟩ :=
    (act_pack hr hx p.hs).mul (act_pack hq hy p.ht).reflect
  exact (h p.s p.hs _ (add_pos_of_pos_of_nonneg (damping_pos n) hd) l hl).order.copy
    (gain_pos p a) (shift_mono p z) (third_factor hs he)

theorem GammaOrder.pattern (h : GammaOrder) (p : Form) {r q : Range}
    (hr : r.C ≤ 1) (hq : q.C ≤ 1) : Pattern p r q :=
  shape_of_order hr hq (h.third p hr hq)

theorem GammaOrder.signs (h : GammaOrder) : Signs :=
  ⟨fun w _ => h.pattern _ le_rfl (cap_high w.band),
    fun w _ => h.pattern _ (cap_high w.band) le_rfl,
    fun _ _ => h.pattern _ le_rfl zero_le_one⟩


end Inverse

end Subthree.Marginal.Extreme

namespace Subthree
open Regular Numeric Marginal Marginal.Extreme

theorem of_gamma_order (order : Inverse.GammaOrder) (estimates : Kernel.ReducedBounds)
    (build : ∀ {s : Setting} (P : Plan s), Listed P → ∀ r : Run P, Lift r)
    (represent : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      (build P hp r).Represented)
    (uses : ∀ {s : Setting} (P : Plan s) (hp : Listed P) (r : Run P),
      Uses (build P hp r) cost) : Conclusion :=
  of_reduced order.signs estimates build represent uses

end Subthree
