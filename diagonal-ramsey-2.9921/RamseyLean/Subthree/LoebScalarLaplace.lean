import Subthree.LoebCorrelationDet

/-! The squared Laplace transform of a centred scalar Gaussian, including variance zero. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {X Y : Ω → ℝ} {J : Type} {H : J → Ω → ℝ}

lemma gaussian_sqrt_map {v : ℝ} (hv : 0 ≤ v) :
    (gaussianReal 0 1).map (fun x => √v * x) = gaussianReal 0 v.toNNReal := by
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  exact Subtype.ext ((Real.sq_sqrt hv).trans (Real.coe_toNNReal v hv).symm)

theorem Normal.square_transform (h : Normal ν X) (hm : Measurable X) :
    (∫ ω, exp (-(X ω ^ 2)) ∂ν)^2 * (1 + 2 * ∫ ω, X ω * X ω ∂ν) = 1 := by
  let v := ∫ ω, X ω ^ 2 ∂ν
  have hv : 0 ≤ v := integral_nonneg fun _ => sq_nonneg _
  have ht : (∫ ω, exp (-(X ω ^ 2)) ∂ν) = √(1/(1+2*v)) := by
    have he := integral_map (μ := ν) hm.aemeasurable
      (f := fun x => exp (-(x^2))) (by fun_prop)
    rw [h,← gaussian_sqrt_map hv,integral_map (by fun_prop) (by fun_prop)] at he
    rw [← he,← Regular.square_laplace (by positivity : 0 ≤ 2*v)]
    apply integral_congr_ae
    filter_upwards with x
    rw [mul_pow,sq_sqrt hv]
    congr 1
    ring
  rw [ht,sq_sqrt (by positivity)]
  simp only [← sq]
  exact div_mul_cancel₀ _ (by positivity : 1 + 2*v ≠ 0)

end Subthree.Frob.Loeb
