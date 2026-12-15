import Subthree.EllipsoidLaw

/-! A positive cutoff at every interior selection probability. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ}
namespace Ellipsoid
variable (C : Ellipsoid m)

def step (r u : ℝ) := if u ≤ r then (1:ℝ) else 0
def lower (r : ℝ) (x) := step r (C.rad x)
def mass (r : ℝ) := ∫ x, C.lower r x ∂stdLaw (Fin m)

lemma step_range (r u) : step r u ∈ Icc (0:ℝ) 1 := by
  unfold step; split <;> simp

lemma lower_range (r x) : C.lower r x ∈ Icc (0:ℝ) 1 := step_range _ _

lemma lower_meas (r) : Measurable (C.lower r) :=
  Measurable.ite (measurableSet_le C.rad_meas measurable_const)
    measurable_const measurable_const

lemma lower_bound (r x) : ‖C.lower r x‖ ≤ 1 := by
  rw [Real.norm_eq_abs,abs_of_nonneg (C.lower_range r x).1]
  exact (C.lower_range r x).2

lemma lower_int (r) : Integrable (C.lower r) (stdLaw (Fin m)) :=
  Integrable.of_bound (C.lower_meas r).aestronglyMeasurable _ (ae_of_all _ (C.lower_bound r))

lemma diffuse (r : ℝ) : ∀ᵐ x ∂stdLaw (Fin m), C.rad x ≠ r := by
  have hf : ∀ᵐ u ∂gammaMeasure ((m:ℝ)/2) 1, u ≠ r := by
    apply (withDensity_absolutelyContinuous _ _).ae_le
    change ∀ᵐ u ∂(volume : Measure ℝ), u ≠ r
    rw [ae_iff]
    simp
  have hc : 0 < Fintype.card (Fin m) := by simpa using C.size
  have he : ∀ᵐ x ∂stdLaw (Fin m), energy x ≠ r := by
    have hg := energy_law hc
    rw [Fintype.card_fin] at hg
    rw [← hg] at hf
    exact (ae_map_iff energy_meas.aemeasurable (by measurability)).mp hf
  refine (ae_map_iff (diagonal_meas C.axis).aemeasurable
    (p := fun x => energy x ≠ r) (measurableSet_eq_fun energy_meas measurable_const).compl).mp ?_
  rw [Rescale.joint C.axis_pos]
  exact (withDensity_absolutelyContinuous _ _).ae_le he

lemma mass_zero : C.mass 0 = 0 := by
  unfold mass
  conv_rhs => rw [← integral_zero (Fin m → ℝ) ℝ (μ := stdLaw (Fin m))]
  apply integral_congr_ae
  filter_upwards [C.diffuse 0] with x hx
  exact ite_eq_right ((lt_of_le_of_ne (C.rad_nonneg x) (Ne.symm hx)).not_ge)

lemma mass_cont : Continuous C.mass := by
  apply continuous_iff_continuousAt.mpr
  intro r
  apply tendsto_integral_filter_of_dominated_convergence (F := C.lower) (f := C.lower r)
    (fun _ => (1:ℝ)) (Eventually.of_forall fun t => (C.lower_meas t).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ (C.lower_bound t)) (integrable_const _)
  filter_upwards [C.diffuse r] with x hx
  apply tendsto_const_nhds.congr'
  rcases hx.lt_or_gt with h|h
  · filter_upwards [lt_mem_nhds h] with u hu
    simp only [lower,step,h.le,hu.le,↓reduceIte]
  filter_upwards [gt_mem_nhds h] with u hu
  simp only [lower,step,h.not_ge,hu.not_ge,↓reduceIte]

lemma mass_limit : Tendsto C.mass atTop (𝓝 1) := by
  have h : (∫ _x, (1:ℝ) ∂stdLaw (Fin m)) = 1 := by simp
  rw [← h]
  apply tendsto_integral_filter_of_dominated_convergence (F := C.lower) (f := fun _ => 1)
    (fun _ => (1:ℝ)) (Eventually.of_forall fun t => (C.lower_meas t).aestronglyMeasurable)
    (Eventually.of_forall fun t => ae_of_all _ (C.lower_bound t)) (integrable_const _)
  filter_upwards with x
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_ge_atTop (C.rad x)] with u hu
  exact (ite_eq_left hu).symm

theorem quantile {d : ℝ} (hd : d ∈ Ioo (0:ℝ) 1) : ∃ r, 0 < r ∧ C.mass r = d := by
  obtain ⟨b,hb,hb'⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (C.mass_limit.eventually (lt_mem_nhds hd.2))).exists
  obtain ⟨r,hr,he⟩ := intermediate_value_Ioo hb.le C.mass_cont.continuousOn
    (show d ∈ Ioo (C.mass 0) (C.mass b) from ⟨by rw [C.mass_zero]; exact hd.1,hb'⟩)
  exact ⟨r,hr.1,he⟩

end Ellipsoid
end Subthree.Regular
