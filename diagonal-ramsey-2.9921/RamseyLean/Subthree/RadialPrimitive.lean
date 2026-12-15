import Subthree.StretchDensity

/-! Differentiate the integral of the radial density using its moving
upper endpoint. Its singularity at zero is integrable for every rank. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ}
namespace Ellipsoid
variable (C : Ellipsoid m)

def primitive (p : Fin m → ℝ) (r : ℝ) :=
  ∫ u in Ioi (0:ℝ), C.rho p u * step r u

lemma primitive_meas : Measurable (fun q : Space m => C.primitive q.1 q.2) := by
  let g (q : Space m × ℝ) := C.rho q.1.1 q.2 * step q.1.2 q.2
  have hg : Measurable g :=
    (C.rho_meas.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (Measurable.ite (measurableSet_le measurable_snd measurable_fst.snd)
        measurable_const measurable_const)
  exact (hg.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioi (0:ℝ)))).measurable

lemma primitive_eq (p : Fin m → ℝ) {r : ℝ} (hr : 0 < r) :
    C.primitive p r = ∫ u in (0:ℝ)..r, C.rho p u := by
  have he (u : ℝ) : C.rho p u * step r u = (Iic r).indicator (C.rho p) u := by
    by_cases h : u ≤ r
    · simp [step,h]
    simp [step,h]
  unfold primitive
  simp_rw [he]
  rw [setIntegral_indicator measurableSet_Iic,intervalIntegral.integral_of_le hr.le]
  rfl

lemma rho_local (p : Fin m → ℝ) {r : ℝ} (hr : 0 < r) :
    IntervalIntegrable (C.rho p) volume 0 r := by
  have he : C.rho p = fun u => GammaLaw.weight ((m:ℝ)/2) u / Gamma ((m:ℝ)/2) * C.bias p u :=
    funext fun u => (C.merge p u).symm
  rw [he]
  exact ((GammaLaw.local_int C.half_size hr.le).div_const _).mul_continuousOn
    (by unfold bias; fun_prop)

lemma rho_cont {p : Fin m → ℝ} {r : ℝ} (hr : 0 < r) :
    ContinuousAt (C.rho p) r := by
  unfold rho
  exact ContinuousAt.mul (by fun_prop) (continuousAt_rpow_const _ _ (.inl hr.ne'))

lemma at_end (p : Fin m → ℝ) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (C.primitive p) (C.rho p r) r := by
  have hm : Measurable (C.rho p) := by unfold rho; fun_prop
  have h := intervalIntegral.integral_hasDerivAt_right (C.rho_local p hr)
    hm.stronglyMeasurable.stronglyMeasurableAtFilter (C.rho_cont hr)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hr] with y hy
  exact C.primitive_eq p hy

def ratioScale (b z : ℝ) := 1+(b^2-1)*z
def endpoint (r z b : ℝ) := r / ratioScale b z
def changeEnd (r z b : ℝ) := -r * (2*b*z) / (ratioScale b z)^2

lemma ratioScale_pos {b z : ℝ} (hb : 0 < b) (hz : z ∈ Icc (0:ℝ) 1) :
    0 < ratioScale b z := by
  rw [ratioScale,show 1+(b^2-1)*z = 1-z + b^2*z by ring]
  rcases hz.2.eq_or_lt with h|h
  · rw [h]; simp [sq_pos_of_pos hb]
  exact add_pos_of_pos_of_nonneg (sub_pos.mpr h) (mul_nonneg (sq_nonneg _) hz.1)

lemma end_deriv {b z : ℝ} (r : ℝ) (hb : 0 < b) (hz : z ∈ Icc (0:ℝ) 1) :
    HasDerivAt (endpoint r z) (changeEnd r z b) b := by
  have h := ((((hasDerivAt_id' b).pow 2).sub_const 1).mul_const z).const_add 1
  convert (hasDerivAt_const b r).div h (ratioScale_pos hb hz).ne' using 1
  · rfl
  simp only [Pi.pow_apply,changeEnd,ratioScale]
  ring

end Ellipsoid
end Subthree.Regular
