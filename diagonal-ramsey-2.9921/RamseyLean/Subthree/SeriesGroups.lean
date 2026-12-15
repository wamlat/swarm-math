import Subthree.SeriesDigits

/-! Interpret the four integer polynomials as an exponential
Taylor sum evaluated along a fourth root of unity. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Values

namespace Series

def value (x j : ℕ) := (part x j:ℝ)/den

lemma value_eq (x : ℕ) {j : ℕ} (hj : j ≤ 3) :
    value x j = ∑ i ∈ Finset.range 8, val x^(4*i+j) / ((4*i+j).factorial:ℝ) := by
  rw [value,part_sum,Nat.cast_sum,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  exact term_eq x (by have := Finset.mem_range.mp hi; omega)

lemma group (f : ℕ → ℂ) (n : ℕ) :
    (∑ i ∈ Finset.range (4*n), f i) =
      ∑ j ∈ Finset.range 4, ∑ i ∈ Finset.range n, f (4*i+j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,ih]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => (Finset.sum_range_succ _ n).symm

lemma along (x : ℕ) {u : ℂ} (hu : u^4 = 1) {j : ℕ} (hj : j ≤ 3) :
    (∑ i ∈ Finset.range 8, ((val x:ℂ)*u)^(4*i+j) / ((4*i+j).factorial:ℂ)) =
      (value x j:ℂ)*u^j := by
  rw [value_eq x hj,Complex.ofReal_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_pow,pow_add u,pow_mul u,hu,one_pow,one_mul,Complex.ofReal_div,
    Complex.ofReal_pow,Complex.ofReal_natCast,div_mul_eq_mul_div]

def four (x : ℕ) (u : ℂ) :=
  (value x 0:ℂ) + value x 1*u + value x 2*u^2 + value x 3*u^3

theorem taylor (x : ℕ) {u : ℂ} (hu : u^4 = 1) :
    (∑ i ∈ Finset.range 32, ((val x:ℂ)*u)^i / (i.factorial:ℂ)) = four x u := by
  rw [show 32 = (4:ℕ)*8 by rfl,group]
  calc
    _ = ∑ j ∈ Finset.range 4, (value x j:ℂ)*u^j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact along x hu (by have := Finset.mem_range.mp hj; omega)
    _ = _ := by simp [Finset.sum_range_succ,four]

end Series

end Values

end Cells

end Sampling

end Subthree.Marginal.Extreme
