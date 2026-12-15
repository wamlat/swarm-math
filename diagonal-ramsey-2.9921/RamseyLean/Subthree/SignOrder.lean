import Subthree.TwoRoots
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! A single negative interval between nonnegative pieces implies the
strict differential inequality for the Laplace transform. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set
open scoped Topology ENNReal

def ray := volume.restrict (Ioi (0:ℝ))

def weighted (g : ℝ → ℝ) (j : ℕ) (x t : ℝ) := (t^j * g t) * exp (x*t)
def laplace (g : ℝ → ℝ) (j : ℕ) (x : ℝ) := ∫ t, weighted g j x t ∂ray

structure Valley (g : ℝ → ℝ) : Prop where
  measurable : Measurable g
  tail : ∃ r : ℝ, 0 ≤ r ∧ ∀ t > r, 0 < g t
  below : {t : ℝ | 0 < t ∧ g t < 0}.OrdConnected
  finite : ∀ j : ℕ, j ≤ 2 → ∀ x : ℝ, x < 0 → Integrable (weighted g j x) ray

namespace Valley
variable {g : ℝ → ℝ} (h : Valley g)
include h

lemma signs : ∃ a b : ℝ, ∀ t > 0, 0 ≤ (t-a)*(t-b)*g t := by
  let s := {t : ℝ | 0 < t ∧ g t < 0}
  by_cases hs : s.Nonempty
  · obtain ⟨r,_,hr⟩ := h.tail
    have hu : BddAbove s := ⟨r,fun t ht => le_of_not_gt (fun hh =>
      (hr t hh).not_gt ht.2)⟩
    have hl : BddBelow s := ⟨0,fun t ht => ht.1.le⟩
    refine ⟨sInf s,sSup s,?_⟩
    intro t ht
    by_cases hg : g t < 0
    · have hm : t ∈ s := ⟨ht,hg⟩
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (csInf_le hl hm))
          (sub_nonpos.mpr (le_csSup hu hm))) hg.le
    · apply mul_nonneg _ (le_of_not_gt hg)
      by_contra! hh
      have hab := (csInf_le hl hs.choose_spec).trans (le_csSup hu hs.choose_spec)
      have ha : sInf s < t := by
        by_contra! ht'
        exact hh.not_ge (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht')
          (sub_nonpos.mpr (ht'.trans hab)))
      have hb : t < sSup s := by
        by_contra! ht'
        exact hh.not_ge (mul_nonneg (sub_nonneg.mpr ha.le) (sub_nonneg.mpr ht'))
      obtain ⟨u,hu',hu''⟩ := exists_lt_of_csInf_lt hs ha
      obtain ⟨v,hv',hv''⟩ := exists_lt_of_lt_csSup hs hb
      exact hg (h.below.out hu' hv' ⟨hu''.le,hv''.le⟩).2
  · refine ⟨0,0,fun t ht => mul_nonneg (mul_self_nonneg _)
      (le_of_not_gt (fun hh => hs ⟨t,ht,hh⟩))⟩

theorem deriv {j : ℕ} (hj : j < 2) {x : ℝ} (hx : x < 0) :
    HasDerivAt (laplace g j) (laplace g (j+1) x) x := by
  have hg := h.measurable
  have hm (k : ℕ) (s : ℝ) : AEStronglyMeasurable (weighted g k s) ray := by
    apply Measurable.aestronglyMeasurable
    unfold weighted
    fun_prop
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := ray)
    (F := weighted g j) (F' := weighted g (j+1))
    (bound := fun t => ‖weighted g (j+1) (x/2) t‖)
    (Iio_mem_nhds (show x < x/2 by linarith)) (Eventually.of_forall (hm j))
    (h.finite _ hj.le x hx) (hm _ _)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht s hs
      unfold weighted
      rw [norm_mul _ (exp _),norm_mul _ (exp _),Real.norm_eq_abs (exp _),Real.norm_eq_abs (exp _),
        abs_of_pos (exp_pos _),abs_of_pos (exp_pos _)]
      exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (le_of_lt hs) (le_of_lt ht))) (norm_nonneg _))
    (h.finite _ hj _ (by linarith)).norm (Eventually.of_forall (fun t s _ => by
      unfold weighted
      convert (((hasDerivAt_id' s).mul_const t).exp.const_mul (t^j*g t)) using 1
      ring))).2

end Valley
end Subthree.Regular
