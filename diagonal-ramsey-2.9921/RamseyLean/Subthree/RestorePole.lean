import Subthree.OrderPole

/-! Closure under single exponential factors and finite products. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

variable {a : ℝ} {A : ℝ → ℂ}

theorem pole_equation (ha : a ≠ 0) (hi : Integrable A) (x : ℝ) :
    HasDerivAt (readout (attach a A)) (a*(readout A x - readout (attach a A) x)) x := by
  let B := attach a A
  have hj := attach_int ha hi
  let d (x u : ℝ) := a*(integrand A x u - integrand B x u)
  have hd (t : ℝ) : Integrable (d t) :=
    ((int_int hi t).sub (int_int hj t)).const_mul _
  have hb (u t : ℝ) : ‖d t u‖ ≤ ‖a‖*(‖A u‖+‖B u‖) := by
    unfold d
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      ((norm_sub_le _ _).trans (add_le_add (int_bound A t u) (int_bound B t u))) (norm_nonneg _)
  have he := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := integrand B) (F' := d) (μ := volume) (x₀ := x)
    (bound := fun u => ‖a‖*(‖A u‖+‖B u‖)) (s := Set.univ)
    Filter.univ_mem (Eventually.of_forall fun t => int_meas hj t)
    (int_int hj x) (hd x).aestronglyMeasurable
    (Eventually.of_forall fun u t _ => hb u t) ((hi.norm.add hj.norm).const_mul _)
    (Eventually.of_forall fun u t _ => pole_deriv ha A t u)).2
  unfold d at he
  rw [integral_const_mul,integral_sub (int_int hi x) (int_int hj x)] at he
  exact he

theorem Good.attach_pole (h : Good A) (ha : a ≠ 0) : Good (attach a A) :=
  ⟨attach_int ha h.int,h.order.solve ha (read_bound (attach_int ha h.int)) (pole_equation ha h.int)⟩

theorem Good.product {ι : Type} (h : Good A) (t : Finset ι) (r : ι → ℝ)
    (hr : ∀ i ∈ t, r i ≠ 0) :
    Good (fun u => A u * ∏ i ∈ t, pole (r i) u) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using h
  | @insert i t hi ih =>
    have ht := (ih fun j hj => hr j (mem_insert_of_mem hj)).attach_pole (hr i (mem_insert_self _ _))
    have he : (fun u => A u * ∏ j ∈ insert i t, pole (r j) u) =
        attach (r i) (fun u => A u * ∏ j ∈ t, pole (r j) u) := by
      ext u
      rw [prod_insert hi,attach]
      ring
    rw [he]
    exact ht

end Inverse

end Subthree.Marginal.Extreme
