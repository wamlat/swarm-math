import Subthree.RealCumulant
import Subthree.CumulantAction

/-! Analytic continuation of the spectral identity. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

open ProbabilityTheory
variable {ν : Measure ℝ} (d : Spectrum ν)

theorem complex_mgf (hc : ∀ n, d.c n ≤ 1) :
    Set.EqOn (complexMGF id ν) (fun z => Complex.exp (cumulant d z)) stripSet := by
  have hsub : Set.Ioo (0:ℝ) 1 ⊆ interior (integrableExpSet id ν) :=
    interior_maximal (fun _ ht => integrable_real d hc ht) isOpen_Ioo
  have h₁ : AnalyticOnNhd ℂ (complexMGF id ν) stripSet :=
    analyticOnNhd_complexMGF.mono fun _ hx => hsub hx
  have h₂ : IsPreconnected stripSet :=
    ((convex_Ioo (𝕜 := ℝ) (0:ℝ) 1).linear_preimage Complex.reLm).isPreconnected
  let t : ℝ := 1/2
  have ht : t ∈ Set.Ioo (0:ℝ) 1 := by norm_num [t]
  have hz : (t:ℂ) ∈ stripSet := ht
  refine h₁.eqOn_of_preconnected_of_frequently_eq (analytic_cumulant d hc) h₂ hz ?_
  have he : Tendsto (fun x : ℝ => (x:ℂ)) (𝓝[≠] t) (𝓝[≠] (t:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨(Complex.continuous_ofReal.tendsto t).mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with x hx
    simpa using hx
  apply he.frequently
  apply Eventually.frequently
  filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht)] with x hx
  exact real_mgf d hc hx

lemma K_spectral {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (hc : ∀ n, d.c n ≤ 1) (u : ℝ) :
    K (spectral d) s u = cumulant d (line s u) := by
  have h := part_sum d hc (strip hs u)
  apply Complex.ext
  · simp only [K,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
      neg_zero,add_zero,spectral,H_zero,cumulant,Complex.re_tsum h]
    simp only [part,Complex.mul_re,Complex.ofReal_im,Complex.ofReal_re,zero_mul,sub_zero]
  · simp only [K,Complex.add_im,Complex.ofReal_im,Complex.mul_I_im,Complex.ofReal_re,
      zero_add,spectral,H_zero,cumulant,Complex.im_tsum h]
    simp only [part,Complex.mul_im,Complex.ofReal_im,Complex.ofReal_re,zero_mul,add_zero]

theorem mgf_line {s : ℝ} (hs : s ∈ Ico (0:ℝ) 1) (hc : ∀ n, d.c n ≤ 1) (u : ℝ) :
    complexMGF id ν (line s u) = Complex.exp (K (spectral d) s u) := by
  have hz : line s u ∈ stripSet := by
    change (line s u).re ∈ Ioo (0:ℝ) 1
    rw [line_re]
    exact ⟨half_pos (add_pos_of_pos_of_nonneg zero_lt_one hs.1),(base_range hs).2⟩
  rw [K_spectral d hs hc u]
  exact complex_mgf d hc hz

end Kernel

end Subthree.Marginal.Extreme
