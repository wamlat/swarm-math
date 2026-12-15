import Subthree.FourierPath

/-! The first variation is the difference of the expected cumulant
fees under the proposed measure and the original one. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

variable {r q : Range} {n : ℕ} {x : ArrayV n} {b : Action} (p : Form)
  {δ v c : ℝ}

lemma integral_change (hr : r.C ≤ 1) (hq : q.C ≤ 1) (hx : x ∈ allowed r n)
    (hb : Controlled q b) (hc : c ∈ Icc 0 r.C) (hd : 0 < δ) (v : ℝ) :
    (2*π)⁻¹ * (∫ u, changeAt p δ x b v c 0 u) =
      v * fee p δ (act x) b c - act x (fee p δ (act x) b) := by
  have hi := insert_int p hr hq (control_act hx) hb (limit_range hr hc) hd
  have hj (i : Fin n) (_ : i ∈ Finset.univ) :
      Integrable (fun u => x.1 i * insertH p δ (act x) b (x.2 i) u) :=
    (insert_int p hr hq (control_act hx) hb (limit_range hr (hx.2.1 i)) hd).const_mul _
  simp only [changeAt,path_zero,act]
  rw [integral_sub (hi.const_mul v) (integrable_finsetSum _ hj),
    integral_const_mul,integral_finsetSum _ hj,mul_sub,mul_sum]
  congr 1
  · exact mul_left_comm _ _ _
  apply sum_congr rfl
  intro i _
  rw [integral_const_mul,fee,mul_left_comm]

theorem variation (hr : r.C ≤ 1) (hq : q.C ≤ 1) (hx : x ∈ allowed r n)
    (hb : Controlled q b) (hd : 0 < δ) :
    Variation (fun a => objective p δ a b) r x (fee p δ (act x) b) := by
  intro c hc v hv
  have hi (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      Integrable (integrand p δ (path (act x) (single v c) t) b) := by
    have ha := control_path (control_act hx) (control_single hc hv) ht
    exact (weight_int.mul_const (exp (ceiling p r q))).mono'
      (cont p hr hq ha hb).aestronglyMeasurable (Eventually.of_forall (bound p hr hq ha hb hd.le))
  have h := right_integral (f := fun t => integrand p δ (path (act x) (single v c) t) b)
    (d := changeAt p δ x b v c) (fun t _ u => path_deriv p _ _ _ _ _ t u) hi
    (fun _ ht u => change_bound p hr hq hx hb hc hv ht u)
    ((int_envelope p hd r q).const_mul _)
  rw [← integral_change p hr hq hx hb hc hd v]
  exact h.const_mul _

def Form.flip (p : Form) : Form := ⟨p.t,p.s,-p.z,p.offset,p.ht,p.hs⟩

lemma swap (δ : ℝ) (a b : Action) : objective p δ a b = objective p.flip δ b a := by
  rw [objective,objective,← integral_neg_eq_self (integrand p.flip δ b a) volume]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun u => by
    have hw : weight (-u) = weight u := by rw [weight_eq,weight_eq,neg_sq]
    have he : phase p.flip δ (-u) = phase p δ u := by simp [phase,Form.flip]
    simp only [integrand,hw,transform,he,neg_neg]
    rw [add_comm (K a p.s u)]
    rfl

end Kernel

end Subthree.Marginal.Extreme
