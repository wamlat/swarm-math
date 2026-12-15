import Subthree.AffineProduct

/-! Exact mass and entropy integrals for a row shift times a diagonal covariance change. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
variable {I : Type} [Fintype I] {b : I → ℝ} (s : I → ℝ)

def slide (s z : I → ℝ) := exp ((∑ i, s i * z i) - (∑ i, (s i)^2)/2)
def stretch (b z : I → ℝ) := ∏ i, weight (b i) (z i)
def surplus (b s : I → ℝ) := ∑ i, gain (b i) (s i)

lemma slide_meas : Measurable (slide s) := by unfold slide; fun_prop

lemma stretch_meas (b : I → ℝ) : Measurable (stretch b) := by unfold stretch weight; fun_prop

lemma factorize (hb : ∀ i, 0 < b i) (z : I → ℝ) :
    slide s z * stretch b z = exp (surplus b s) * likelihood b s z := by
  rw [slide,Finset.sum_div,← Finset.sum_sub_distrib,Real.exp_sum,stretch,
    surplus,Real.exp_sum,likelihood,← Finset.prod_mul_distrib,← Finset.prod_mul_distrib]
  exact prod_congr rfl fun i _ => combine (hb i) _ _

theorem integral (hb : ∀ i, 0 < b i) :
    Cost (stdLaw I) (fun z => slide s z * stretch b z)
      (exp (surplus b s)) (exp (surplus b s) * (surplus b s + rent b s)) := by
  apply Cost.from_density (push_meas s b) (like_meas s b) (fun x => (like_pos s hb x).le)
    (push_law s hb) ((slide_meas s).mul (stretch_meas b)) (factorize s hb)
  apply ((HasMean.const _ (surplus b s)).add (log_likelihood s hb)).congr _ rfl
  intro z
  rw [Pi.mul_apply,factorize s hb,Real.log_mul (exp_pos _).ne' (like_pos s hb _).ne',Real.log_exp]

end Normal
end Subthree.Ent
