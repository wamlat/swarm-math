import Subthree.LoebTwoPoint

/-! Increasing nonnegative functions of a single real variable are positively associated. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory Compare
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
  {f g : ℝ → ℝ≥0∞} {X Y : Ω → ℝ} {d : ℝ}

theorem chebyshev (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (hf : Measurable f) (hg : Measurable g) (hf' : Monotone f) (hg' : Monotone g) :
    (∫⁻ x, f x ∂μ) * (∫⁻ x, g x ∂μ) ≤ ∫⁻ x, f x * g x ∂μ := by
  have ht (x : ℝ) : f x * (∫⁻ y, g y ∂μ) + (∫⁻ y, f y ∂μ) * g x ≤
      f x * g x + (∫⁻ y, f y * g y ∂μ) := by
    have he := lintegral_mono (μ := μ) (monotone_pairs hf' hg' x)
    rw [lintegral_add_left (f := fun y => f x * g y) (measurable_const.mul hg),lintegral_const_mul _ hg,
      lintegral_mul_const _ hf,lintegral_add_left measurable_const,lintegral_const,
      measure_univ,mul_one] at he
    exact he
  have h := lintegral_mono (μ := μ) ht
  rw [lintegral_add_left (f := fun x => f x * (∫⁻ y, g y ∂μ)) (hf.mul measurable_const),lintegral_mul_const _ hf,
    lintegral_const_mul _ hg,lintegral_add_left (f := fun x => f x * g x) (hf.mul hg),lintegral_const,
    measure_univ,mul_one,← two_mul,← two_mul] at h
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).mp h

end Subthree.Frob.Loeb
