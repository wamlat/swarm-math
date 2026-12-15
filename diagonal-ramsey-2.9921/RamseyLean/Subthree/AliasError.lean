import Subthree.AliasSeries

/-! The nonzero integer frequencies contribute at most the total
mass on the two boundaries divided by the exponential gap. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

variable {F : ℂ → ℂ} {t : ℝ}

lemma coefficient_zero (F : ℂ → ℂ) : coeff F 0 = ∫ x, traceFn F x := by
  simp [coeff,Real.fourier_real_eq_integral_exp_smul]

theorem leakage_bound (ht : 0 < t) (hl : BandBound F (-t)) (hr : BandBound F t) :
    Summable (coeff F) ∧
      ‖(∑' n, coeff F n) - ∫ x, traceFn F x‖ ≤ leakage F t := by
  obtain ⟨ha,hb⟩ := alias_pos ht hl
  obtain ⟨hc,hd⟩ := alias_neg ht hr
  obtain ⟨hs,he⟩ := split_int ha hc
  refine ⟨hs,?_⟩
  rw [he,coefficient_zero,add_assoc,add_sub_cancel_left,leakage,add_div]
  exact (norm_add_le _ _).trans (add_le_add hb hd)

lemma weight_le {x : ℝ} (hx : x ≠ 0) :
    Kernel.weight x ≤ (x^2)⁻¹ := by
  rw [Kernel.weight_eq]
  exact inv_anti₀ (sq_pos_of_ne_zero hx) (le_add_of_nonneg_left (by norm_num))

lemma BandBound.trace_cont (h : BandBound F t) : Continuous (traceFn F) := by
  rw [← on_axis]
  exact h.cont left_mem_uIcc

lemma BandBound.trace_int (h : BandBound F t) : Integrable (traceFn F) := by
  rw [← on_axis]
  exact h.int left_mem_uIcc

lemma BandBound.bigO (h : BandBound F t) :
    Asymptotics.IsBigO (cocompact ℝ) (traceFn F) (fun x : ℝ => |x| ^ (-(2:ℝ))) := by
  obtain ⟨C,hc⟩ := h.decay
  apply Asymptotics.isBigO_iff.mpr
  refine ⟨|C|,?_⟩
  filter_upwards [(isCompact_singleton (x := (0:ℝ))).compl_mem_cocompact] with x hx
  have hn : x ≠ 0 := hx
  have hh := hc (x:ℂ) (by rw [Complex.ofReal_im]; exact left_mem_uIcc)
  rw [Complex.ofReal_re] at hh
  rw [Real.rpow_neg (abs_nonneg _),Real.rpow_two,sq_abs,Real.norm_of_nonneg (by positivity)]
  exact hh.trans (mul_le_mul (le_abs_self _) (weight_le hn) (Kernel.weight_pos _).le (abs_nonneg _))


end Sampling

end Subthree.Marginal.Extreme
