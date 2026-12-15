import Subthree.PointCutoff

/-! Cutting a square integrable function to sets eventually containing almost every point converges in L². -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
open Loeb
variable {F : ℕ → Ω → ℝ} {X : Ω → ℝ}

theorem cut_converges {T : ℕ → Set Ω} (hm : ∀ n, MeasurableSet (T n))
    (ht : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, ω ∈ T n) (hx : Measurable X) (hi : MemLp X 2 P) :
    Tendsto (fun n => eLpNorm ((T n).indicator X - X) 2 P) atTop (𝓝 0) := by
  let g (n : ℕ) := (T n).indicator X - X
  have hg (n : ℕ) : MemLp (g n) 2 P := (hi.indicator (hm n).nullMeasurableSet).sub hi
  have hm' (n : ℕ) : Measurable (g n) := (hx.indicator (hm n)).sub hx
  have he : Tendsto (fun n => second P (g n)) atTop (𝓝 0) := by
    have hd : ∫ _ : Ω, (0:ℝ) ∂P = 0 := integral_zero _ _
    rw [← hd]
    apply tendsto_integral_of_dominated_convergence (fun ω => X ω ^ 2)
      (fun n => ((hm' n).pow_const 2).aestronglyMeasurable)
      ((memLp_two_iff_integrable_sq hx.aestronglyMeasurable).mp hi)
    · intro n
      apply Eventually.of_forall
      intro ω
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      by_cases h : ω ∈ T n
      · simp only [g,Pi.sub_apply,Set.indicator_of_mem h,sub_self]
        exact le_trans (by norm_num : (0:ℝ)^2 ≤ 0) (sq_nonneg _)
      simp only [g,Pi.sub_apply,Set.indicator_of_notMem h,zero_sub,neg_sq,le_refl]
    filter_upwards [ht] with ω hω
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hω] with n hn
    simp [g,hn]
  have hz := ENNReal.tendsto_ofReal he.sqrt
  rw [sqrt_zero,ENNReal.ofReal_zero] at hz
  exact hz.congr fun n => (norm_second (hg n)).symm

end Subthree.Frob.Prefix
