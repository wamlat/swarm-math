import Subthree.OrderEquation
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! A real inverse transform, with the normalizing constant absorbed
into its input. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Inverse
open scoped ComplexConjugate


def oscillation (x u : ℝ) := Complex.exp (((u*x:ℝ):ℂ)*Complex.I)
def integrand (A : ℝ → ℂ) (x u : ℝ) := (A u * oscillation x u).re
def readout (A : ℝ → ℂ) (x : ℝ) := ∫ u, integrand A x u

structure Good (A : ℝ → ℂ) : Prop where
  int : Integrable A
  order : Ordered (readout A)

variable {A : ℝ → ℂ}

lemma osc_norm (x u : ℝ) : ‖oscillation x u‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma osc_cont (x : ℝ) : Continuous (oscillation x) := by unfold oscillation; fun_prop

lemma int_bound (A : ℝ → ℂ) (x u : ℝ) : ‖integrand A x u‖ ≤ ‖A u‖ := by
  rw [integrand,Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul,osc_norm,mul_one])

lemma int_meas (h : Integrable A) (x : ℝ) : AEStronglyMeasurable (integrand A x) volume :=
  Complex.continuous_re.comp_aestronglyMeasurable
    (h.aestronglyMeasurable.mul (osc_cont x).aestronglyMeasurable)

lemma int_int (h : Integrable A) (x : ℝ) : Integrable (integrand A x) :=
  h.norm.mono' (int_meas h x) (Eventually.of_forall (int_bound A x))

lemma read_bound (h : Integrable A) (x : ℝ) : |readout A x| ≤ ∫ u, ‖A u‖ := by
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_of_norm_le h.norm (Eventually.of_forall (int_bound A x))

lemma good_limit {B : ℕ → ℝ → ℂ} {g : ℝ → ℝ} (h : ∀ i, Good (B i)) (hg : Integrable g)
    (hb : ∀ i u, ‖B i u‖ ≤ g u) (ht : ∀ u, Tendsto (fun i => B i u) atTop (𝓝 (A u))) :
    Good A := by
  constructor
  · exact hg.mono' (aestronglyMeasurable_of_tendsto_ae _ (fun i => (h i).int.aestronglyMeasurable)
      (Eventually.of_forall ht)) (Eventually.of_forall fun u =>
        le_of_tendsto (ht u).norm (Eventually.of_forall fun i => hb i u))
  apply Ordered.limit (fun i => (h i).order)
  intro x
  apply tendsto_integral_of_dominated_convergence g
  · exact fun i => int_meas (h i).int x
  · exact hg
  · exact fun i => Eventually.of_forall fun u => (int_bound _ _ _).trans (hb i u)
  exact Eventually.of_forall fun u =>
    Complex.continuous_re.continuousAt.tendsto.comp ((ht u).mul_const (oscillation x u))

end Inverse

end Subthree.Marginal.Extreme
