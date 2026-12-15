import Subthree.FourierInsert

/-! A one-sided differentiation lemma. Only the segment from the
initial point to its admissible competitor needs a uniform bound. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel


lemma right_deriv {f : ℝ → ℝ} {d : ℝ} : HasDerivWithinAt f d (Ioi 0) 0 ↔
    Tendsto (fun t => (f t - f 0)/t) (𝓝[>] 0) (𝓝 d) := by
  have he : Set.Ioi (0:ℝ) \ {0} = Set.Ioi (0:ℝ) := by
    ext x
    exact ⟨fun h => h.1,fun hx => ⟨hx,(show (0:ℝ) < x from hx).ne'⟩⟩
  rw [hasDerivWithinAt_iff_tendsto_slope,he]
  simp only [funext (slope_def_field f 0),sub_zero]

lemma right_integral {f d : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hd : ∀ t ∈ Icc (0:ℝ) 1, ∀ u, HasDerivAt (fun v => f v u) (d t u) t)
    (hf : ∀ t ∈ Icc (0:ℝ) 1, Integrable (f t))
    (hb : ∀ t ∈ Icc (0:ℝ) 1, ∀ u, ‖d t u‖ ≤ g u)
    (hg : Integrable g) :
    HasDerivWithinAt (fun t => ∫ u, f t u) (∫ u, d 0 u) (Ioi 0) 0 := by
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Set.Ioc (0:ℝ) 1 := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds zero_lt_one)] with t h h'
    exact ⟨h,le_of_lt h'⟩
  rw [right_deriv]
  have hs : Tendsto (fun t => ∫ u, (f t u - f 0 u)/t) (𝓝[>] 0) (𝓝 (∫ u, d 0 u)) := by
    apply tendsto_integral_filter_of_dominated_convergence g
    · filter_upwards [ht] with t h
      exact (((hf _ ⟨h.1.le,h.2⟩).sub (hf 0 h₀)).div_const t).aestronglyMeasurable
    · filter_upwards [ht] with t h
      apply Eventually.of_forall
      intro u
      have hi : Set.Icc (0:ℝ) t ⊆ Set.Icc (0:ℝ) 1 := Icc_subset_Icc le_rfl h.2
      obtain ⟨v,hv,he⟩ := exists_hasDerivAt_eq_slope (fun w => f w u) (fun w => d w u) h.1
        (fun w hw => (hd w (hi hw) u).continuousAt.continuousWithinAt)
        (fun w hw => hd w (hi (Ioo_subset_Icc_self hw)) u)
      rw [sub_zero] at he
      rw [← he]
      exact hb v (hi (Ioo_subset_Icc_self hv)) u
    · exact hg
    exact Eventually.of_forall fun u => right_deriv.mp (hd 0 h₀ u).hasDerivWithinAt
  apply hs.congr'
  filter_upwards [ht] with t h
  rw [integral_div,integral_sub (hf _ ⟨h.1.le,h.2⟩) (hf 0 h₀)]

end Kernel

end Subthree.Marginal.Extreme
