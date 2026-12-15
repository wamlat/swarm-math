import Subthree.GaussianScale
import Subthree.LaplaceUnique

/-! For standard normals a measurable statistic unchanged by
positive scalar multiplication is independent of the radius. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace Rescale
open _root_.Subthree.Regular.Frame

variable {ι : Type} [Fintype ι]

def energy (x : ι → ℝ) := (∑ i, (x i)^2)/2

lemma nonneg (x : ι → ℝ) : 0 ≤ energy x := by unfold energy; positivity

lemma energy_meas : Measurable (energy (ι := ι)) := by unfold energy; fun_prop

lemma product_weight {t b : ℝ} (he : (b^2)⁻¹ = 1+t) (x : ι → ℝ) :
    (∏ i, weight b (x i)) = (b^Fintype.card ι)⁻¹ * exp (-t*energy x) := by
  simp only [weight,he,add_sub_cancel_left,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,inv_pow,← Real.exp_sum,
    ← Finset.mul_sum,← Finset.sum_div,energy]

lemma restricted {t b : ℝ} (hb : 0 < b) (he : (b^2)⁻¹ = 1+t)
    {s : Set (ι → ℝ)} (hs : MeasurableSet s)
    (hi : diagonal (fun _ => b) ⁻¹' s = s) :
    (∫ x in s, exp (-t*energy x) ∂stdLaw ι) = b^Fintype.card ι * (stdLaw ι).real s := by
  have hm := (joint (ι := ι) (b := fun _ => b) (fun _ => hb))
  have hv := congrArg (fun μ : Measure (ι → ℝ) => μ s) hm
  rw [Measure.map_apply (diagonal_meas _) hs,hi,withDensity_apply _ hs] at hv
  simp_rw [product_weight he] at hv
  have h : (stdLaw ι).real s =
      ∫ x in s, (b^Fintype.card ι)⁻¹ * exp (-t*energy x) ∂stdLaw ι := by
    rw [measureReal_def,hv,integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ (fun x => by dsimp; positivity)) (by apply Measurable.aestronglyMeasurable; unfold energy; fun_prop)]
  rw [integral_const_mul] at h
  rw [h,mul_inv_cancel_left₀ (by positivity : b^Fintype.card ι ≠ 0)]

lemma laplace {s : Set (ι → ℝ)} (hs : MeasurableSet s) (hp : stdLaw ι s ≠ 0)
    (hi : ∀ b : ℝ, 0 < b → diagonal (fun _ => b) ⁻¹' s = s)
    {t : ℝ} (ht : 0 ≤ t) :
    (∫ x, exp (-t*energy x) ∂(stdLaw ι)[|s]) =
      ∫ x, exp (-t*energy x) ∂stdLaw ι := by
  let b := √(1 / (1+t))
  have hb : 0 < b := by unfold b; positivity
  have he : (b^2)⁻¹ = 1+t := by unfold b; rw [Real.sq_sqrt (by positivity),one_div,inv_inv]
  have hu := restricted (ι := ι) hb he MeasurableSet.univ (by simp)
  rw [Measure.restrict_univ,probReal_univ,mul_one] at hu
  rw [ProbabilityTheory.cond,integral_smul_measure,restricted hb he hs (hi b hb),hu,
    ENNReal.toReal_inv,smul_eq_mul,measureReal_def]
  have hn := ENNReal.toReal_pos hp (measure_ne_top _ _)
  field_simp

theorem independent {A : Type} [MeasurableSpace A] {f : (ι → ℝ) → A} (hf : Measurable f)
    (hi : ∀ (b : ℝ), 0 < b → ∀ x, f (diagonal (fun _ => b) x) = f x) :
    IndepFun f energy (stdLaw ι) := by
  apply indepFun_iff_measure_inter_preimage_eq_mul.mpr
  intro a t ha ht
  let s := f ⁻¹' a
  have hs := hf ha
  by_cases hp : stdLaw ι s = 0
  · exact (measure_mono_null inter_subset_left hp).trans
      (show stdLaw ι s * stdLaw ι (energy ⁻¹' t) = 0 by rw [hp,zero_mul]).symm
  have hstat (b : ℝ) (hb : 0 < b) : diagonal (fun _ => b) ⁻¹' s = s := by
    ext x
    simp only [s,mem_preimage,hi b hb]
  have : IsProbabilityMeasure ((stdLaw ι)[|s]) := cond_isProbabilityMeasure hp
  have hm (μ : Measure (ι → ℝ)) [IsProbabilityMeasure μ] :
      IsProbabilityMeasure (μ.map energy) :=
    (Measure.isProbabilityMeasure_map_iff energy_meas.aemeasurable).mpr inferInstance
  have he : ((stdLaw ι)[|s]).map energy = (stdLaw ι).map energy := by
    apply Laplace.unique
    · exact (ae_map_iff energy_meas.aemeasurable measurableSet_Ici).mpr (ae_of_all _ nonneg)
    · exact (ae_map_iff energy_meas.aemeasurable measurableSet_Ici).mpr (ae_of_all _ nonneg)
    intro n
    rw [integral_map energy_meas.aemeasurable (by fun_prop),
      integral_map energy_meas.aemeasurable (by fun_prop)]
    exact laplace hs hp hstat (by positivity)
  have hv := congrArg (fun μ : Measure ℝ => μ t) he
  rw [Measure.map_apply energy_meas ht,Measure.map_apply energy_meas ht,
    cond_apply hs] at hv
  change stdLaw ι (s ∩ energy ⁻¹' t) = stdLaw ι s * _
  rw [← hv,ENNReal.mul_inv_cancel_left hp (measure_ne_top _ _)]

end Rescale
end Subthree.Regular
