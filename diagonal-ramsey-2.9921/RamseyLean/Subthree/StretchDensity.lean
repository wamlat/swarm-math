import Subthree.Stretch

/-! First derivative of the cutoff probability by scaling the
Gaussian density with the cutoff set held fixed. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame Rescale

variable {m : ℕ}
namespace Ellipsoid
variable (C : Ellipsoid m)

def deficit (r : ℝ) (i : Fin m) :=
  ∫ x, (1-(x i)^2)*C.lower r x ∂stdLaw (Fin m)

lemma bounded_sq {r : ℝ} {x : Fin m → ℝ} (h : C.rad x ≤ r) (i : Fin m) :
    (x i)^2 ∈ Icc (0:ℝ) (2*r/C.a i) := by
  refine ⟨sq_nonneg _,(le_div_iff₀ (C.pos i)).mpr ?_⟩
  linarith only [C.rad_bound x i,h]

theorem derivative_density (r : ℝ) (i : Fin m) :
    HasDerivAt (C.moved r i) (-C.deficit r i) 1 := by
  let F := fun b (x : Fin m → ℝ) => Rescale.weight b (x i) * C.lower r x
  let G := fun b (x : Fin m → ℝ) => slope b ((x i)^2) * C.lower r x
  obtain ⟨B,hB,hb⟩ := slope_bound (2*r/C.a i)
  have hm (u : ℝ) : Measurable (F u) :=
    ((weight_meas u).comp (measurable_pi_apply _)).mul (C.lower_meas _)
  have hg : Measurable (G 1) := by
    apply Measurable.mul _ (C.lower_meas _)
    unfold slope
    fun_prop
  have hi : Integrable (F 1) (stdLaw (Fin m)) := by
    simpa [F,Rescale.weight] using C.lower_int r
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := stdLaw (Fin m)) (F := F) (F' := G) (bound := fun _ => B)
    (Icc_mem_nhds (by norm_num : (1/2:ℝ) < 1) (by norm_num : (1:ℝ) < 2))
    (Eventually.of_forall fun b => (hm b).aestronglyMeasurable) hi
    hg.aestronglyMeasurable (by
      filter_upwards with x b hu
      by_cases hx : C.rad x ≤ r
      · simpa only [G,lower,step,hx,↓reduceIte,mul_one] using hb b hu _ (C.bounded_sq hx i)
      simp only [G,lower,step,hx,↓reduceIte,mul_zero,norm_zero]
      exact hB) (integrable_const _) (by
      filter_upwards with x b hu
      exact (slope_at (lt_of_lt_of_le (by norm_num) hu.1) (x i)).mul_const _)
  have he : (∫ x, G 1 x ∂stdLaw (Fin m)) = -C.deficit r i := by
    rw [deficit,← integral_neg]
    apply integral_congr_ae
    filter_upwards with x
    simp only [G,slope,one_pow,inv_one,sub_self,neg_zero,zero_mul,exp_zero]
    ring
  rw [← he]
  refine h.2.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds zero_lt_one] with b hb'
  exact C.moved_eq r i hb'

end Ellipsoid
end Subthree.Regular
