import Subthree.ProductTilt

/-! Diagonal scaling of independent standard normals. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

namespace Rescale
open _root_.Subthree.Regular.Frame

def weight (b x : ℝ) := b⁻¹ * exp (-((b^2)⁻¹-1)*(x^2/2))

lemma weight_pos {b : ℝ} (hb : 0 < b) (x : ℝ) : 0 < weight b x :=
  mul_pos (inv_pos.mpr hb) (exp_pos _)

lemma weight_meas (b : ℝ) : Measurable (weight b) := by unfold weight; fun_prop

lemma density {b : ℝ} (hb : 0 < b) (x : ℝ) :
    gaussianPDFReal 0 (NNReal.mk (b^2) (sq_nonneg _)) x = gaussianPDFReal 0 1 x * weight b x := by
  change (√(2*π*b^2))⁻¹ * exp (-(x-0)^2/(2*b^2)) = _
  rw [weight,gaussianPDFReal,NNReal.coe_one,mul_one,mul_one,sub_zero,
    sqrt_mul (by positivity : 0 ≤ 2*π),sqrt_sq hb.le,mul_inv]
  rw [show -(x^2)/(2*b^2) = -(x^2)/2 + -((b^2)⁻¹-1)*(x^2/2) by field_simp; ring,exp_add]
  ring

theorem single {b : ℝ} (hb : 0 < b) :
    (gaussianReal 0 1).map (b * ·) =
      (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (weight b x)) := by
  have hv : NNReal.mk (b^2) (sq_nonneg _) ≠ 0 :=
    fun he => (sq_pos_of_pos hb).ne' (congrArg (fun x : NNReal => (x:ℝ)) he)
  rw [gaussianReal_map_const_mul,mul_zero,mul_one,gaussianReal_of_var_ne_zero 0 hv,
    gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (weight_meas _).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards with x
  rw [Pi.mul_apply,gaussianPDF_def,gaussianPDF_def]
  dsimp only
  rw [density hb,ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

variable {ι : Type} [Fintype ι]

def diagonal (b : ι → ℝ) (x : ι → ℝ) (i : ι) := b i * x i

omit [Fintype ι] in
lemma diagonal_meas (b : ι → ℝ) : Measurable (diagonal b) := by
  unfold diagonal; fun_prop

theorem joint {b : ι → ℝ} (hb : ∀ i, 0 < b i) :
    (stdLaw ι).map (diagonal b) = (stdLaw ι).withDensity
      (fun x => ENNReal.ofReal (∏ i, weight (b i) (x i))) := by
  have hm (i : ι) : Measurable (b i * ·) := measurable_const.mul measurable_id
  have hq (i : ι) : IsProbabilityMeasure ((gaussianReal 0 1).map (b i * ·)) :=
    (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).mpr inferInstance
  have hh (i : ι) : IsProbabilityMeasure ((gaussianReal 0 1).withDensity
      (fun x => ENNReal.ofReal (weight (b i) x))) := by
    rw [← single (hb i)]
    exact hq i
  unfold diagonal stdLaw
  rw [Measure.pi_map_pi (fun i => (hm i).aemeasurable)]
  simp_rw [single (hb _)]
  exact product _ (fun i => weight_meas (b i)) (fun i x => (weight_pos (hb i) x).le) hh

end Rescale
end Subthree.Regular
