import Subthree.AnalyticCumulant
import Mathlib.Probability.Moments.ComplexMGF

/-! Match the given real Laplace identity to the analytic exponential. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Kernel

open ProbabilityTheory
variable {ν : Measure ℝ} (d : Spectrum ν) {t : ℝ}

lemma small_arg {c : ℝ} (hc : c ≤ 1) (ht : t ∈ Ioo (0:ℝ) 1) : c*t < 1 :=
  (mul_le_of_le_one_left ht.1.le hc).trans_lt ht.2

lemma part_real (i : ℕ) (h : d.c i ≤ 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    part d i (t:ℂ) = (atom (d.c i) t : ℂ) := by
  by_cases hn : d.c i = 0
  · simp [part,amount,atom,hn]
  have he := Complex.ofReal_ne_zero.mpr hn
  have hz : (t:ℂ).re ∈ Ico (0:ℝ) 1 := ⟨ht.1.le,ht.2⟩
  rw [part,H_log hz ⟨d.hc i,h⟩ hn,amount,atom,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_neg,
    Complex.ofReal_log (sub_nonneg.mpr (small_arg h ht).le)]
  push_cast
  field_simp

lemma integrable_real (hc : ∀ n, d.c n ≤ 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    Integrable (fun x => exp (t*x)) ν := by
  obtain ⟨u,_,hu⟩ := d.transform t ht.2 (fun i => small_arg (hc i) ht)
  have hp : 0 ≤ᵐ[ν] (fun x => exp (t*x)) := Eventually.of_forall fun _ => (exp_pos _).le
  exact ⟨(by fun_prop : Measurable (fun x : ℝ => exp (t*x))).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal hp).mpr (hu.trans_lt ENNReal.ofReal_lt_top)⟩

theorem real_mgf (hc : ∀ n, d.c n ≤ 1) (ht : t ∈ Ioo (0:ℝ) 1) :
    complexMGF id ν (t:ℂ) = Complex.exp (cumulant d t) := by
  obtain ⟨u,h,hu⟩ := d.transform t ht.2 (fun i => small_arg (hc i) ht)
  have hp : 0 ≤ᵐ[ν] (fun x => exp (t*x)) := Eventually.of_forall fun _ => (exp_pos _).le
  rw [← ofReal_integral_eq_lintegral_ofReal (integrable_real d hc ht) hp,
    ENNReal.ofReal_eq_ofReal_iff (integral_nonneg_of_ae hp) (exp_pos _).le] at hu
  have he : cumulant d t = ((d.g*t^2/2+u:ℝ):ℂ) := by
    rw [cumulant,← h.tsum_eq,Complex.ofReal_add,Complex.ofReal_tsum]
    simp_rw [fun i => part_real d i (hc i) ht]
    push_cast
    ring
  rw [complexMGF_ofReal,he,← Complex.ofReal_exp,← hu]
  rfl

end Kernel

end Subthree.Marginal.Extreme
