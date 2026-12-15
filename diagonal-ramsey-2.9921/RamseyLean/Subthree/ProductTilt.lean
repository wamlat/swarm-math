import Subthree.StandardFrame

/-! Change the density of each factor in a finite product.
The normalization follows from ordinary product integration. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace Rescale

variable {ι : Type} [Fintype ι] {μ : Measure ℝ} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
lemma normalized {f : ℝ → ℝ} (hm : Measurable f) (hp : ∀ x, 0 ≤ f x)
    (hq : IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (f x)))) :
    (∫ x, f x ∂μ) = 1 := by
  have h := hq.measure_univ
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at h
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp) hm.aestronglyMeasurable,h,
    ENNReal.toReal_one]

theorem product (f : ι → ℝ → ℝ) (hm : ∀ i, Measurable (f i)) (hp : ∀ i x, 0 ≤ f i x)
    (hq : ∀ i, IsProbabilityMeasure (μ.withDensity (fun x => ENNReal.ofReal (f i x)))) :
    Measure.pi (fun i => μ.withDensity (fun x => ENNReal.ofReal (f i x))) =
      (Measure.pi (fun _ : ι => μ)).withDensity
        (fun x => ENNReal.ofReal (∏ i, f i (x i))) := by
  let M := Measure.pi (fun _ : ι => μ)
  let F := fun x : ι → ℝ => ∏ i, f i (x i)
  have hm' : Measurable F := by unfold F; fun_prop
  have hp' (x) : 0 ≤ F x := Finset.prod_nonneg fun i _ => hp i _
  have he : (∫ x, F x ∂M) = 1 := by
    unfold F M
    rw [integral_fintype_prod_eq_prod f]
    exact Finset.prod_eq_one (fun i _ => normalized (hm i) (hp i) (hq i))
  have hi := Integrable.of_integral_ne_zero (he.trans_ne one_ne_zero)
  let ρ := M.withDensity (fun x => ENNReal.ofReal (F x))
  have : IsProbabilityMeasure ρ := by
    constructor
    unfold ρ
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hp'),he,ENNReal.ofReal_one]
  change _ = ρ
  refine Measure.pi_eq (fun s hs => ?_)
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ρ _)
    (by rw [← Measure.pi_pi]; exact measure_ne_top _ _)).mp
  rw [ENNReal.toReal_prod]
  unfold ρ
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hp') hm'.aestronglyMeasurable]
  unfold M F
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod f]
  apply Finset.prod_congr rfl
  intro i _
  rw [withDensity_apply _ (hs i),
    ← integral_eq_lintegral_of_nonneg_ae (ae_of_all _ (hp i)) (hm i).aestronglyMeasurable]

end Rescale
end Subthree.Regular
