import Subthree.SampleTail
import Mathlib.Analysis.Fourier.PoissonSummation

/-! The infinite trapezoidal rule from Poisson summation, then
truncation to the central sample and N pairs of frequencies. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

def sample (F : ℂ → ℂ) (n : ℤ) := traceFn F n

def partialSum (f : ℤ → ℂ) (N : ℕ) :=
  f 0 + (∑ n ∈ Finset.range N, positive f n) + ∑ n ∈ Finset.range N, negative f n

variable {F : ℂ → ℂ} {t M : ℝ} {N : ℕ}

theorem infinite_rule (ht : 0 < t) (hl : BandBound F (-t)) (hr : BandBound F t) :
    ‖(∑' n, sample F n) - ∫ x, traceFn F x‖ ≤ leakage F t := by
  obtain ⟨hs,he⟩ := leakage_bound ht hl hr
  have hp := Real.tsum_eq_tsum_fourier_of_rpow_decay_of_summable hr.trace_cont
    (by norm_num : (1:ℝ)<2) hr.bigO hs 0
  have hq : (∑' n, sample F n) = ∑' n, coeff F n := by
    simpa only [sample,coeff,zero_add,AddCircle.coe_zero,fourier_eval_zero,mul_one] using hp
  rwa [hq]

lemma truncated {f : ℤ → ℂ} (hn : 0 < N) (hm : 0 ≤ M)
    (hp : ∀ n : ℕ, N ≤ n → ‖positive f n‖ ≤ M / ((n:ℝ)+1)^2)
    (hq : ∀ n : ℕ, N ≤ n → ‖negative f n‖ ≤ M / ((n:ℝ)+1)^2) :
    ‖partialSum f N - ∑' n, f n‖ ≤ 2*M/N := by
  obtain ⟨hu,ha⟩ := tail_bound hn hm hp
  obtain ⟨hv,hb⟩ := tail_bound hn hm hq
  rw [norm_sub_rev,(split_int hu hv).2,partialSum,add_sub_add_comm,add_sub_add_left_eq_sub,
    mul_div_assoc,two_mul]
  exact (norm_add_le _ _).trans (add_le_add ha hb)

theorem finite_rule (ht : 0 < t) (hl : BandBound F (-t)) (hr : BandBound F t)
    (hn : 0 < N) (hm : 0 ≤ M)
    (hp : ∀ n : ℕ, N ≤ n → ‖positive (sample F) n‖ ≤ M / ((n:ℝ)+1)^2)
    (hq : ∀ n : ℕ, N ≤ n → ‖negative (sample F) n‖ ≤ M / ((n:ℝ)+1)^2) :
    (partialSum (sample F) N).re - 2*M/N - leakage F t ≤ (∫ x, traceFn F x).re := by
  have ha := (Complex.abs_re_le_norm _).trans (truncated hn hm hp hq)
  have hb := (Complex.abs_re_le_norm _).trans (infinite_rule ht hl hr)
  rw [Complex.sub_re] at ha hb
  linarith only [(abs_le.mp ha).2,(abs_le.mp hb).2]


end Sampling

end Subthree.Marginal.Extreme
