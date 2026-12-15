import Subthree.TableBounds

/-! The weighting of the second table cancels pi in the last-term
correction. The factor that remains is rational for every row. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

namespace Tables

def ratio (h : ℝ) (n : ℕ) := (1/4+(h*n)^2)/(h^2*n)
def last (h : ℝ) (n : ℕ) (U V : Table) := (U n).mag*(V n).mag*ratio h n

variable {X Y : Cell} {p : Form} {h r t v w : ℝ} {k n N : ℕ} {U V : Table}

lemma coeff_ratio (hh : 0 < h) (hn : 0 < n) :
    coeff h n * ratio h n = (π*h*n)⁻¹ := by
  rw [coeff,ite_eq_right hn.ne',weight_eq,ratio]
  have hp : 0 < 1/4+(h*n)^2 := by positivity
  field_simp

lemma ratio_nn (h : ℝ) (n : ℕ) : 0 ≤ ratio h n := by unfold ratio; positivity

lemma tail_product (hh : 0 < h) (hx : First p h X U n) (hy : Second p h Y V n)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    amplitude p (X.point r t) (Y.point v w) (h*n)*coeff h n ≤ (U n).mag*(V n).mag := by
  unfold First at hx
  unfold Second at hy
  have hf := hx.mag (strip p.hs _) hr ht
  have hg := hy.mag (strip p.ht _) hv hw
  rw [norm_mul,phase_norm,one_mul] at hf
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (coeff_nn hh.le _),mul_comm] at hg
  rw [amplitude,mul_assoc]
  exact mul_le_mul hf hg (mul_nonneg (norm_nonneg _) (coeff_nn hh.le _)) ((norm_nonneg _).trans hf)

lemma tail_bound (hh : 0 < h) (hn : 0 < n)
    (hx : First p h X U n) (hy : Second p h Y V n)
    (hr : r ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1)
    (hv : v ∈ Icc (0:ℝ) 1) (hw : w ∈ Icc (0:ℝ) 1) :
    amplitude p (X.point r t) (Y.point v w) (h*n)/(π*h*n) ≤ last h n U V := by
  rw [last,div_eq_mul_inv,← coeff_ratio hh hn,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (tail_product hh hx hy hr ht hv hw) (ratio_nn h n)

end Tables

end Cells

end Sampling

end Subthree.Marginal.Extreme
