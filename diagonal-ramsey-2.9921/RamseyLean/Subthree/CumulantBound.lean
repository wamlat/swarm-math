import Subthree.CumulantKernel

/-! A bound independent of the imaginary part for the real cumulant.
The full complex cumulant grows at most quadratically. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

variable {z : ℂ} {c : ℝ}

lemma core_cont (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    ContinuousOn (core z c) (Icc (0:ℝ) 1) := by
  apply ContinuousOn.mul (by fun_prop : ContinuousOn (fun v : ℝ => (v:ℂ)) _)
  apply ContinuousOn.div continuousOn_const
  · unfold den; fun_prop
  exact fun _ hv => ne hz (inside hv hc)

lemma core_int (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    IntervalIntegrable (core z c) volume 0 1 := by
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact core_cont hz hc

lemma H_norm (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    ‖H z c‖ ≤ ‖z‖^2/(1-z.re) := by
  have he := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := core z c) (a := 0) (b := 1) (C := ‖z‖^2/(1-z.re)) (fun v hv =>
      core_norm hz hc (by rw [uIoc_of_le zero_le_one] at hv; exact ⟨hv.1.le,hv.2⟩))
  simpa [H] using he

lemma H_real (hz : z.re ∈ Ico (0:ℝ) 1) (hc : c ∈ Icc (0:ℝ) 1) :
    (H z c).re ≤ z.re^2/(1-z.re) := by
  have he : (H z c).re = ∫ v in (0:ℝ)..1, (core z c v).re := by
    rw [H,intervalIntegral.integral_of_le zero_le_one,intervalIntegral.integral_of_le zero_le_one]
    exact (integral_re (core_int hz hc).1).symm
  have hv : IntervalIntegrable (fun v => (core z c v).re) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact Complex.continuous_re.comp_continuousOn (core_cont hz hc)
  rw [he]
  apply le_trans (intervalIntegral.integral_mono_on zero_le_one hv
    (intervalIntegrable_const) (fun v h => core_real hz hc h))
  simp

end Kernel

end Subthree.Marginal.Extreme
