import Subthree.TailOrder

/-! Multiplication by the Gaussian in frequency gives convolution
with the heat kernel. Here we prove the needed real variable fact. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate

def heat (D x : ℝ) := Real.sqrt (π / D) * exp (-(x^2)/(4*D))
def scaled (D : ℝ) (B : ℝ → ℝ) (x y : ℝ) := B y * heat D (x-y) / heat D x

variable {D : ℝ} {B : ℝ → ℝ}

lemma heat_pos (hd : 0 < D) (x : ℝ) : 0 < heat D x := by unfold heat; positivity

lemma heat_cont (D : ℝ) : Continuous (heat D) := by unfold heat; fun_prop

lemma heat_cap (hd : 0 < D) (x : ℝ) : heat D x ≤ Real.sqrt (π/D) := by
  apply mul_le_of_le_one_right (by positivity)
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (sq_nonneg _)) (by positivity))

lemma conv_int (hd : 0 < D) (hb : Integrable B) (x : ℝ) :
    Integrable (fun y => B y * heat D (x-y)) := by
  have hc : Continuous (fun y => heat D (x-y)) := (heat_cont _).comp (by fun_prop : Continuous (fun y => x-y))
  apply (hb.norm.mul_const (Real.sqrt (π/D))).mono'
    (hb.aestronglyMeasurable.mul hc.aestronglyMeasurable)
  exact Eventually.of_forall fun y => by
    rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (heat_pos hd _).le]
    exact mul_le_mul_of_nonneg_left (heat_cap hd _) (norm_nonneg _)

lemma scaled_int (hd : 0 < D) (hb : Integrable B) (x : ℝ) :
    Integrable (scaled D B x) := (conv_int hd hb x).div_const _

lemma scaled_step (D : ℝ) (B : ℝ → ℝ) (x h y : ℝ) :
    scaled D B (x+h) y = exp (h/(2*D)*y)*scaled D B x y := by
  unfold scaled heat
  rw [mul_div_assoc (B y), mul_div_assoc (B y), mul_div_mul_comm, mul_div_mul_comm,
    ← Real.exp_sub, ← Real.exp_sub]
  have he : -((x+h-y)^2)/(4*D) - -((x+h)^2)/(4*D) =
      h/(2*D)*y + (-((x-y)^2)/(4*D) - -(x^2)/(4*D)) := by ring
  rw [he,Real.exp_add]
  ring

lemma scaled_compare (D k x h y : ℝ)
    (he : 0 ≤ (exp (h/(2*D)*y)-k)*((exp (h/(2*D)*y)-1)*B y)) :
    k * (scaled D B (x+h) y - scaled D B x y) ≤
      scaled D B (x+h+h) y - scaled D B (x+h) y := by
  rw [scaled_step D B (x+h),scaled_step D B x]
  have hp (t) : 0 ≤ heat D t := by unfold heat; positivity
  unfold scaled
  apply sub_nonneg.mp
  convert mul_nonneg he (div_nonneg (hp (x-y)) (hp x)) using 1
  ring


end Inverse

end Subthree.Marginal.Extreme
