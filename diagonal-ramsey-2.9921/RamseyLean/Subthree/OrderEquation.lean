import Subthree.OrderLimit

/-! A bounded solution of a first-order linear equation preserves the
sign order of its source, for either sign of the rate. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

variable {f g : ℝ → ℝ} {a M : ℝ}

lemma scaled_limit {l : Filter ℝ} (h : Tendsto (fun t => a*t) l atBot)
    (hb : ∀ t, |f t| ≤ M) :
    Tendsto (fun t => exp (a*t) * f t) l (𝓝 0) := by
  have he := (Real.tendsto_exp_atBot.comp h).mul_const M
  rw [zero_mul] at he
  apply squeeze_zero_norm _ he
  intro t
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos (exp_pos _),Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hb t) (exp_pos _).le

lemma scaled_equation (h : ∀ t, HasDerivAt f (a*(g t - f t)) t) (t : ℝ) :
    HasDerivAt (fun x => exp (a*x) * f x) (a * exp (a*t) * g t) t := by
  convert (((hasDerivAt_id' t).const_mul a).exp.fun_mul (h t)) using 1
  ring

theorem Ordered.solve (hg : Ordered g) (ha : a ≠ 0) (hb : ∀ t, |f t| ≤ M)
    (hd : ∀ t, HasDerivAt f (a*(g t - f t)) t) : Ordered f := by
  have ho : Ordered (fun t => exp (a*t) * f t) := by
    rcases lt_or_gt_of_ne ha with h|h
    · have hs : Ordered (fun t => -a * exp (a*t) * g t) :=
        hg.copy (k := id) (m := fun t => -a * exp (a*t))
          (fun _ => mul_pos (neg_pos.mpr h) (exp_pos _)) strictMono_id (fun _ => rfl)
      apply hs.right _ (scaled_limit (tendsto_const_nhds.neg_mul_atTop h tendsto_id) hb)
      intro t
      simpa only [neg_mul,neg_neg] using scaled_equation hd t
    have hs : Ordered (fun t => a * exp (a*t) * g t) :=
      hg.copy (k := id) (m := fun t => a * exp (a*t))
        (fun _ => mul_pos h (exp_pos _)) strictMono_id (fun _ => rfl)
    exact hs.left (scaled_equation hd)
      (scaled_limit (tendsto_const_nhds.pos_mul_atBot h tendsto_id) hb)
  apply ho.copy (m := fun t => (exp (a*t))⁻¹) (k := id)
    (fun _ => inv_pos.mpr (exp_pos _)) strictMono_id
  intro t
  exact (inv_mul_cancel_left₀ (exp_pos _).ne' _).symm

end Inverse

end Subthree.Marginal.Extreme
