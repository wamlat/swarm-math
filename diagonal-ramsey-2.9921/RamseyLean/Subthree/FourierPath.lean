import Subthree.CumulantPath
import Subthree.RightIntegral

/-! Derivative of the integrand along a segment of variance measures. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel


def changeAt {n : ℕ} (p : Form) (δ : ℝ) (x : ArrayV n) (b : Action) (v c t u : ℝ) :=
  let a := path (act x) (single v c) t
  v * insertH p δ a b c u - act x (fun d => insertH p δ a b d u)

variable {r q : Range} {n : ℕ} {x : ArrayV n} {b : Action} (p : Form)
  {δ v c t : ℝ}

theorem path_deriv (δ : ℝ) (x : ArrayV n) (b : Action) (v c t u : ℝ) :
    HasDerivAt (fun w => integrand p δ (path (act x) (single v c) w) b u)
      (changeAt p δ x b v c t u) t := by
  have h := (((K_deriv (act x) v c t p.s u).add_const (K b p.t (-u))).add_const (phase p δ u)).cexp
  have hd := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h).const_mul (weight u)
  let a := path (act x) (single v c) t
  have he : changeAt p δ x b v c t u = weight u *
      (transform p δ a b u * ((v:ℂ)*H (line p.s u) c - K (act x) p.s u)).re := by
    change v * insertH p δ a b c u - act x (fun d => insertH p δ a b d u) = _
    rw [insert_act,insertH,mul_sub,Complex.sub_re,mul_left_comm (transform _ _ _ _ _),
      Complex.mul_re (v:ℂ),Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    ring
  rw [he]
  exact hd

lemma norm_act (hx : x ∈ allowed r n) {D : ℝ} {f : ℝ → ℝ}
    (h : ∀ c ∈ Icc 0 r.C, ‖f c‖ ≤ D) : ‖act x f‖ ≤ mass x * D := by
  rw [act,mass,sum_mul]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [norm_mul,Real.norm_of_nonneg (hx.1 i)]
  exact mul_le_mul_of_nonneg_left (h _ (hx.2.1 i)) (hx.1 i)

lemma change_bound (hr : r.C ≤ 1) (hq : q.C ≤ 1) (hx : x ∈ allowed r n)
    (hb : Controlled q b) (hc : c ∈ Icc 0 r.C) (hv : v ∈ Icc r.L r.W)
    (ht : t ∈ Icc (0:ℝ) 1) (u : ℝ) :
    ‖changeAt p δ x b v c t u‖ ≤ (v + mass x) * envelope p r q δ u := by
  have ha := control_path (control_act hx) (control_single hc hv) ht
  rw [add_mul]
  apply (norm_sub_le _ _).trans
  apply add_le_add
  · rw [norm_mul,Real.norm_of_nonneg (r.low.trans hv.1)]
    exact mul_le_mul_of_nonneg_left (insert_bound p hr hq ha hb (limit_range hr hc) u)
      (r.low.trans hv.1)
  exact norm_act hx (fun _ h => insert_bound p hr hq ha hb (limit_range hr h) u)

end Kernel

end Subthree.Marginal.Extreme
