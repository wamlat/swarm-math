import Subthree.GridTail

/-! Combine positive and negative samples in the exact convention
of the certificate, including the separate weight at zero. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

open Kernel

def gridSum (p : Form) (d e : Data) (h : ℝ) (N : ℕ) :=
  term p d e h 0 + ∑ n ∈ Finset.range N, 2 * term p d e h (h*((n:ℝ)+1))

def discrete (p : Form) (d e : Data) (h : ℝ) (N : ℕ) :=
  gridSum p d e h N - amplitude p d e (h*N)/(π*h*N)

variable (p : Form) (d e : Data) (h : ℝ) (N : ℕ)

lemma partial_eq :
    (partialSum (sample (dilate h (density p d e))) N).re =
      exp p.offset * gridSum p d e h N := by
  unfold partialSum gridSum
  rw [Complex.add_re,Complex.add_re,Complex.re_sum,Complex.re_sum]
  simp only [positive,negative,sample_real,Int.cast_neg,Int.cast_add,Int.cast_natCast,
    Int.cast_zero,Int.cast_one,mul_neg,term_even,mul_zero]
  rw [mul_add,Finset.mul_sum,add_assoc,← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  ring

lemma discrete_eq :
    (partialSum (sample (dilate h (density p d e))) N).re - 2*tailCost p d e h N/N =
      exp p.offset * discrete p d e h N := by
  rw [partial_eq,tailCost,discrete]
  ring


end Sampling

end Subthree.Marginal.Extreme
