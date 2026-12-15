import Subthree.VariationShape

/-! A strict one-crossing inequality for Laplace integrals. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Turns

def ray := volume.restrict (Set.Ioi (0:ℝ))
def sample (f : ℝ → ℝ) (x t : ℝ) := f t * exp (x*t)
def L (f : ℝ → ℝ) (x : ℝ) := ∫ t, sample f x t ∂ray
def Falls (f : ℝ → ℝ) : Prop :=
  ∃ u v, 0 < u ∧ u < v ∧ 0 < f u ∧ f v < 0

variable {f : ℝ → ℝ} {x y : ℝ}

lemma on_ray : ∀ᵐ t ∂ray, 0 < t := ae_restrict_mem measurableSet_Ioi

lemma ray_ne (a : ℝ) : ∀ᵐ t ∂ray, t ≠ a := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  simp

lemma lift_positive (hf : ¬ f =ᵐ[ray] 0) (hi : Integrable (sample f x) ray)
    (hx : 0 ≤ L f x) : ∃ t, 0 < t ∧ 0 < f t := by
  by_contra! h
  have hn : 0 ≤ᵐ[ray] (-sample f x) := by
    filter_upwards [on_ray] with t ht
    exact neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg (h t ht) (exp_pos _).le)
  have hz := (integral_eq_zero_iff_of_nonneg_ae hn hi.neg).mp
    (le_antisymm (by simp only [Pi.neg_apply,integral_neg]; exact neg_nonpos.mpr hx) (integral_nonneg_of_ae hn))
  apply hf
  filter_upwards [hz] with t ht
  simpa [sample,(exp_pos (x*t)).ne'] using ht

lemma crossing (hs : ¬ Falls f) (hp : ∃ t, 0 < t ∧ 0 < f t) :
    ∃ a, (∀ t, 0 < t → t < a → f t ≤ 0) ∧ (∀ t, a < t → 0 ≤ f t) := by
  let s := {t | 0 < t ∧ 0 < f t}
  have hl : BddBelow s := ⟨0,fun _ h => h.1.le⟩
  refine ⟨sInf s,fun t ht hu => le_of_not_gt fun h => hu.not_ge (csInf_le hl ⟨ht,h⟩),?_⟩
  intro t ht
  obtain ⟨u,hu,hu'⟩ := exists_lt_of_csInf_lt (show s.Nonempty from hp) ht
  exact le_of_not_gt (fun h => hs ⟨u,t,hu.1,hu',hu.2,h⟩)

lemma strict_lift (hf : ¬ f =ᵐ[ray] 0) (hi : Integrable (sample f x) ray)
    (hj : Integrable (sample f y) ray) (hxy : x < y) (hx : 0 ≤ L f x)
    (hs : ¬ Falls f) : 0 < L f y := by
  obtain ⟨a,ha,hb⟩ := crossing hs (lift_positive hf hi hx)
  let D (t : ℝ) := sample f y t - exp ((y-x)*a) * sample f x t
  have he (t : ℝ) : D t = f t * (exp (y*t) - exp ((y-x)*a + x*t)) := by
    unfold D sample
    rw [exp_add]
    ring
  have hd : Integrable D ray := hj.sub (hi.const_mul _)
  have hn : 0 ≤ᵐ[ray] D := by
    filter_upwards [on_ray] with t ht
    change 0 ≤ D t
    rw [he]
    rcases lt_or_ge t a with h|h
    · exact mul_nonneg_of_nonpos_of_nonpos (ha _ ht h)
        (sub_nonpos.mpr (exp_le_exp.mpr (by linarith only [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr h)])))
    rcases h.eq_or_lt with rfl|h
    · rw [show (y-x)*a + x*a = y*a by ring,sub_self,mul_zero]
    exact mul_nonneg (hb _ h) (sub_nonneg.mpr (exp_le_exp.mpr (by linarith only [mul_pos (sub_pos.mpr hxy) (sub_pos.mpr h)])))
  have hg : 0 < ∫ t, D t ∂ray := by
    apply lt_of_le_of_ne (integral_nonneg_of_ae hn)
    intro hz
    apply hf
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hd).mp hz.symm,ray_ne a] with t ht ht'
    change D t = 0 at ht
    rw [he] at ht
    apply (mul_eq_zero.mp ht).resolve_right
    intro h
    have hk := exp_injective (sub_eq_zero.mp h)
    exact (mul_ne_zero (sub_ne_zero.mpr hxy.ne') (sub_ne_zero.mpr ht')) (by linarith)
  unfold D at hg
  rw [integral_sub hj (hi.const_mul _),integral_const_mul] at hg
  exact (mul_nonneg (exp_pos _).le hx).trans_lt (sub_pos.mp hg)

end Turns

end Subthree.Marginal.Extreme
