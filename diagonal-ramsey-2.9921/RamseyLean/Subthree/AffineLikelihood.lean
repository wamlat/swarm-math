import Subthree.TiltDensity
import Subthree.GaussianScale

/-! One-dimensional completion of the square for a shifted row and rescaled column. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
variable {I : Type} [Fintype I] {b : ℝ}

def shift (s x : ℝ) := exp (s*x - s^2/2)
def aff (b s x : ℝ) := b*x + b^2*s
def ratio (b s x : ℝ) := b⁻¹ * exp (x^2/2 - (x-b^2*s)^2/(2*b^2))
def gain (b s : ℝ) := (b^2-1)*s^2/2

lemma ratio_pos (hb : 0 < b) (s x : ℝ) : 0 < ratio b s x :=
  mul_pos (inv_pos.mpr hb) (exp_pos _)

lemma ratio_meas (b s : ℝ) : Measurable (ratio b s) := by unfold ratio; fun_prop

lemma aff_meas (b s : ℝ) : Measurable (aff b s) := by unfold aff; fun_prop

lemma ratio_pdf (hb : 0 < b) (s x : ℝ) :
    gaussianPDFReal (b^2*s) (NNReal.mk (b^2) (sq_nonneg _)) x =
      gaussianPDFReal 0 1 x * ratio b s x := by
  change (√(2*π*b^2))⁻¹ * exp (-(x-b^2*s)^2/(2*b^2)) = _
  rw [ratio,gaussianPDFReal,NNReal.coe_one,mul_one,mul_one,sub_zero,
    sqrt_mul (by positivity : 0 ≤ 2*π),sqrt_sq hb.le,mul_inv,mul_mul_mul_comm _ (exp _),
    ← exp_add]
  congr 2
  ring

lemma ratio_law (hb : 0 < b) (s : ℝ) :
    (gaussianReal 0 1).map (aff b s) =
      (gaussianReal 0 1).withDensity (fun x => ENNReal.ofReal (ratio b s x)) := by
  have hv : NNReal.mk (b^2) (sq_nonneg _) ≠ 0 :=
    fun he => (sq_pos_of_pos hb).ne' (congrArg (fun x : NNReal => (x:ℝ)) he)
  change (gaussianReal 0 1).map ((fun x => x + b^2*s) ∘ (b * ·)) = _
  rw [← Measure.map_map (by fun_prop) (by fun_prop),gaussianReal_map_const_mul,
    gaussianReal_map_add_const,mul_zero,zero_add,mul_one,gaussianReal_of_var_ne_zero _ hv,
    gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (ratio_meas _ _).ennreal_ofReal]
  apply withDensity_congr_ae
  filter_upwards with x
  rw [Pi.mul_apply,gaussianPDF_def,gaussianPDF_def]
  dsimp only
  rw [ratio_pdf hb,ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]

lemma combine (hb : 0 < b) (s x : ℝ) :
    shift s x * weight b x = exp (gain b s) * ratio b s x := by
  rw [shift,weight,ratio,mul_left_comm,mul_left_comm (exp (gain b s)),← exp_add,← exp_add]
  congr 2
  unfold gain
  field_simp
  ring

end Normal
end Subthree.Ent
