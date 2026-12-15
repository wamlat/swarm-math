import Subthree.GramSpectrum

/-! Scalar estimates for soft and sharp cutoffs. The soft cutoff
increases as the threshold decreases. Comparing a threshold with
twice that threshold controls the distance to the sharp cutoff. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

def soft (δ x : ℝ) := capInv δ x * x

def sharp (δ x : ℝ) := if δ < x then (1:ℝ) else 0

variable {δ η x : ℝ}

lemma soft_nn (hd : 0 < δ) (hx : 0 ≤ x) : 0 ≤ soft δ x :=
  mul_nonneg (cap_pos hd _).le hx

lemma soft_le (hd : 0 < δ) (x : ℝ) : soft δ x ≤ 1 := by
  rw [soft,capInv,one_div,inv_mul_le_iff₀ (hd.trans_le (le_max_right x δ)),mul_one]
  exact le_max_left _ _

lemma soft_mono (hd : 0 < δ) (h : δ ≤ η) (hx : 0 ≤ x) :
    soft η x ≤ soft δ x :=
  mul_le_mul_of_nonneg_right
    (one_div_le_one_div_of_le (hd.trans_le (le_max_right x _)) (max_le_max le_rfl h)) hx

lemma soft_increment (hd : 0 < δ) (h : δ ≤ η) (hx : 0 ≤ x) :
    (soft δ x - soft η x)^2 ≤ soft δ x ^ 2 - soft η x ^ 2 := by
  nlinarith only [mul_nonneg (soft_nn (hd.trans_le h) hx)
    (sub_nonneg.mpr (soft_mono hd h hx))]

lemma cutoff_error (hd : 0 < δ) (x : ℝ) :
    (soft δ x - sharp δ x)^2 ≤ 4*(soft δ x - soft (2*δ) x)^2 := by
  unfold sharp
  split
  next h =>
    have he : soft δ x = 1 := by
      rw [soft,capInv,max_eq_left h.le,one_div,inv_mul_cancel₀ (hd.trans h).ne']
    rw [he,sub_self,zero_pow (by decide : 2 ≠ 0)]
    positivity
  next h =>
    unfold soft capInv
    rw [max_eq_right (not_lt.mp h),max_eq_right (by linarith : x ≤ 2*δ)]
    exact le_of_eq (by field_simp; ring)

lemma sharp_error (hd : 0 < δ) (hx : 0 ≤ x) : |(1-sharp δ x)^2 * x| ≤ δ := by
  unfold sharp
  split
  · simpa using hd.le
  next h => simpa [abs_of_nonneg hx] using not_lt.mp h

lemma capped_error_scalar (hd : 0 < δ) (hx : 0 ≤ x) : |(capInv δ x)^2 * x| ≤ 1/δ := by
  have hp := cap_pos hd x
  rw [abs_of_nonneg (by positivity),sq,mul_assoc]
  exact (mul_le_of_le_one_right hp.le (soft_le hd x)).trans
    ((le_abs_self _).trans (cap_bound hd x))

end Subthree.Frob
