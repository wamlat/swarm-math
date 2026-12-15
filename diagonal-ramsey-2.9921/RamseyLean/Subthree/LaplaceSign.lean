import Subthree.SignOrder

/-! The differential inequality is strict because the integrand is
positive on an entire tail of the positive half-line. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set
namespace Valley
variable {g : ℝ → ℝ} (h : Valley g)

include h in
theorem differential {a b : ℝ} (hs : ∀ t > 0, 0 ≤ (t-a)*(t-b)*g t)
    (x : ℝ) (hx : x < 0) :
    0 < laplace g 2 x - (a+b)*laplace g 1 x + a*b*laplace g 0 x := by
  let F := fun t => weighted g 2 x t - (a+b)*weighted g 1 x t + a*b*weighted g 0 x t
  have id (t : ℝ) : F t = (t-a)*(t-b)*g t*exp (x*t) := by
    unfold F weighted
    ring
  have hf := h.finite 2 le_rfl x hx
  have hi := (h.finite 1 (by decide) x hx).const_mul (a+b)
  have hj := (h.finite 0 (by decide) x hx).const_mul (a*b)
  have hn : 0 ≤ᵐ[ray] F := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [id]
    exact mul_nonneg (hs t ht) (exp_pos _).le
  have hk : 0 < ray (Function.support F) := by
    obtain ⟨c,hc,ht⟩ := h.tail
    let w := max c (max a b)
    have hw : 0 ≤ w := hc.trans (le_max_left _ _)
    have hh : Ioo w (w+1) ⊆ Function.support F := by
      intro t h'
      have hc' : c < t := (le_max_left _ _).trans_lt h'.1
      have ha : a < t := ((le_max_left a b).trans (le_max_right _ _)).trans_lt h'.1
      have hb : b < t := ((le_max_right a b).trans (le_max_right _ _)).trans_lt h'.1
      rw [Function.mem_support,id]
      exact (mul_pos (mul_pos (mul_pos (sub_pos.mpr ha) (sub_pos.mpr hb))
        (ht t hc')) (exp_pos _)).ne'
    refine lt_of_lt_of_le ?_ (measure_mono hh)
    rw [ray,Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo w (w+1) ⊆ Ioi 0 from fun _ h' => hw.trans_lt h'.1),
      Real.volume_Ioo,ENNReal.ofReal_pos]
    linarith
  have hu : Integrable F ray := (hf.sub hi).add hj
  have hp := (integral_pos_iff_support_of_nonneg_ae hn hu).mpr hk
  unfold F at hp
  have hi' : Integrable (fun t => weighted g 2 x t - (a+b)*weighted g 1 x t) ray := hf.sub hi
  rw [integral_add hi' hj,integral_sub hf hi,integral_const_mul,integral_const_mul] at hp
  exact hp

def transform : Transform where
  L := laplace g 0
  D := laplace g 1
  E := laplace g 2
  a := h.signs.choose
  b := h.signs.choose_spec.choose
  first := fun _ hx => h.deriv (by decide : 0 < 2) hx
  second := fun _ hx => h.deriv (by decide : 1 < 2) hx
  strict := h.differential h.signs.choose_spec.choose_spec

end Valley
end Subthree.Regular
