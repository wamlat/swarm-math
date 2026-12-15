import Subthree.Ellipsoid

/-! Change of variables for integration on the positive ellipsoid.
The final angular expectation uses unweighted standard normals. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ}
namespace Ellipsoid
variable (C : Ellipsoid m)

abbrev Space (m : ℕ) := (Fin m → ℝ) × ℝ
def polar (x : Fin m → ℝ) := (direction x,energy x)
def lift (F : Space m → ℝ) (q : Space m) := C.bias q.1 q.2 * F q

lemma polar_meas : Measurable (polar (m := m)) := direction_meas.prodMk energy_meas

lemma lift_meas {F : Space m → ℝ} (h : Measurable F) : Measurable (C.lift F) := by
  unfold lift bias rate
  fun_prop

lemma rescale {F : Space m → ℝ} (h : Measurable F)
    (hi : Integrable (fun x => F (C.pair x)) (stdLaw (Fin m))) :
    Integrable (C.lift F) ((stdLaw (Fin m)).map polar) ∧
    (∫ x, F (C.pair x) ∂stdLaw (Fin m)) =
      ∫ q, C.lift F q ∂(stdLaw (Fin m)).map polar := by
  have hv : Measurable (fun x : Fin m → ℝ => ∏ i, Rescale.weight (C.axis i) (x i)) :=
    Finset.measurable_prod _ fun i _ => (weight_meas _).comp (measurable_pi_apply _)
  have hp (x : Fin m → ℝ) : 0 ≤ ∏ i, Rescale.weight (C.axis i) (x i) :=
    (Finset.prod_pos fun i _ => weight_pos (C.axis_pos i) (x i)).le
  simp only [C.density] at hp
  have hf := h.comp polar_meas
  have hh : Integrable (F ∘ polar)
      ((stdLaw (Fin m)).map (Rescale.diagonal C.axis)) :=
    (integrable_map_measure hf.aestronglyMeasurable (diagonal_meas _).aemeasurable).mpr hi
  rw [Rescale.joint C.axis_pos,integrable_withDensity_iff_integrable_smul'
    hv.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))] at hh
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul,C.density] at hh
  refine ⟨(integrable_map_measure (C.lift_meas h).aestronglyMeasurable
    polar_meas.aemeasurable).mpr hh,?_⟩
  change (∫ x, (F ∘ polar) (Rescale.diagonal C.axis x) ∂stdLaw (Fin m)) = _
  rw [← integral_map (diagonal_meas _).aemeasurable hf.aestronglyMeasurable,
    Rescale.joint C.axis_pos,integral_withDensity_eq_integral_toReal_smul
    hv.ennreal_ofReal (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)),
    integral_map polar_meas.aemeasurable (C.lift_meas h).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofReal (hp _),smul_eq_mul,C.density,lift,polar,Function.comp_apply]

include C in
lemma polar_law :
    (stdLaw (Fin m)).map polar =
      ((stdLaw (Fin m)).map direction).prod (gammaMeasure ((m:ℝ)/2) 1) := by
  have hc : 0 < Fintype.card (Fin m) := by simpa using C.size
  unfold polar
  rw [free.map_prod_eq_prod_map_map direction_meas.aemeasurable energy_meas.aemeasurable,
    energy_law hc,Fintype.card_fin]

theorem integral {F : Space m → ℝ} (h : Measurable F)
    (hi : Integrable (fun x => F (C.pair x)) (stdLaw (Fin m))) :
    (∫ x, F (C.pair x) ∂stdLaw (Fin m)) =
      ∫ x, ∫ u in Ioi (0:ℝ), C.rho (direction x) u * F (direction x,u) ∂volume
        ∂stdLaw (Fin m) := by
  have : IsProbabilityMeasure ((stdLaw (Fin m)).map direction) :=
    (Measure.isProbabilityMeasure_map_iff direction_meas.aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (gammaMeasure ((m:ℝ)/2) 1) := by
    rw [← Fintype.card_fin m,← energy_law (by simpa using C.size)]
    exact (Measure.isProbabilityMeasure_map_iff energy_meas.aemeasurable).mpr inferInstance
  obtain ⟨hj,he⟩ := C.rescale h hi
  rw [C.polar_law] at hj he
  rw [he,integral_prod _ hj,integral_map direction_meas.aemeasurable
    hj.integral_prod_left.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards with x
  rw [GammaLaw.weighted C.half_size]
  simp only [lift,← mul_assoc,C.merge]

end Ellipsoid
end Subthree.Regular
