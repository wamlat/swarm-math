import Subthree.ScaleSecant

/-! Lower bounds for the elementary denominators on a full interval
of scales. -/
noncomputable section
namespace Subthree.Marginal.Extreme
open Set Real MeasureTheory Filter Finset
open scoped Topology ENNReal

namespace Sampling
open scoped FourierTransform ComplexConjugate

namespace Cells
open Kernel

structure Span where
  c : ℝ
  d : ℝ
  low : 0 ≤ c
  le : c ≤ d
  high : d ≤ 1

namespace Span
variable (s : Span) {z : ℂ} {a v : ℝ}

def region := Icc s.c s.d
def mid := (s.c+s.d)/2
def radius := (s.d-s.c)/2
def D (z : ℂ) := 1-s.d*z.re
def E (z : ℂ) := Real.sqrt ((s.D z)^2 + (s.c*z.im)^2)

lemma subset : s.region ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc s.low s.high
lemma mid_mem : s.mid ∈ s.region := by
  unfold mid
  exact ⟨by linarith [s.le],by linarith [s.le]⟩
lemma radius_nn : 0 ≤ s.radius := div_nonneg (sub_nonneg.mpr s.le) (by norm_num)
lemma mid_dist (ha : a ∈ s.region) : |a-s.mid| ≤ s.radius := by
  unfold mid radius
  exact abs_le.mpr ⟨by linarith [ha.1],by linarith [ha.2]⟩

lemma D_pos (hz : z.re ∈ Ico (0:ℝ) 1) : 0 < s.D z :=
  sub_pos.mpr ((mul_le_of_le_one_left hz.1 s.high).trans_lt hz.2)
lemma E_pos (hz : z.re ∈ Ico (0:ℝ) 1) : 0 < s.E z :=
  Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos (s.D_pos hz)) (sq_nonneg _))

lemma den_real (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ s.region) (hv : v ∈ Icc (0:ℝ) 1) :
    s.D z ≤ (den z (v*a)).re := by
  rw [rd,D]
  apply sub_le_sub_left
  exact mul_le_mul_of_nonneg_right ((mul_le_of_le_one_left (s.subset ha).1 hv.2).trans ha.2) hz.1

lemma den_norm (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ s.region) (hv : v ∈ Icc (0:ℝ) 1) :
    v*s.E z ≤ ‖den z (v*a)‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [mul_pow,E,Real.sq_sqrt (by positivity),← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply,← sq,← sq,iden,mul_add]
  apply add_le_add
  · rw [← mul_pow]
    have he := (s.D_pos hz).le
    exact pow_le_pow_left₀ (mul_nonneg hv.1 he)
      ((mul_le_of_le_one_left he hv.2).trans (s.den_real hz ha hv)) 2
  rw [neg_sq,mul_pow,mul_pow,mul_pow]
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ s.low ha.1 2) (sq_nonneg _)) (sq_nonneg _)

lemma node_D (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ s.region) (hv : v ∈ Icc (0:ℝ) 1) :
    ‖node z a v‖ ≤ v*(‖z‖/s.D z) := by
  rw [node,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hv.1,← mul_div_assoc]
  exact div_le_div_of_nonneg_left (mul_nonneg hv.1 (norm_nonneg _)) (s.D_pos hz)
    ((s.den_real hz ha hv).trans ((le_abs_self _).trans (Complex.abs_re_le_norm _)))

lemma node_E (hz : z.re ∈ Ico (0:ℝ) 1) (ha : a ∈ s.region) (hv : v ∈ Icc (0:ℝ) 1) :
    ‖node z a v‖ ≤ ‖z‖/s.E z := by
  rw [node,norm_div,norm_mul,Complex.norm_real,Real.norm_of_nonneg hv.1,
    div_le_div_iff₀ (norm_pos_iff.mpr (Kernel.ne hz (inside hv (s.subset ha)))) (s.E_pos hz)]
  rw [mul_comm v, mul_assoc]
  exact mul_le_mul_of_nonneg_left (s.den_norm hz ha hv) (norm_nonneg _)

end Span

end Cells

end Sampling

end Subthree.Marginal.Extreme
