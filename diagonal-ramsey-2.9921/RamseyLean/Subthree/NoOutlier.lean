import Subthree.AngleIdentity

/-! Use the direction (y,-x) in the two-dimensional restriction
of the conditional covariance Hessian. No eigenvalue argument or
determinant test is required. -/
noncomputable section
namespace Subthree.Regular.Tilt
open Real MeasureTheory Filter Set
open scoped Topology

variable {n x y d : ℝ}

def Nonpositive (n x y d : ℝ) : Prop :=
  ∀ v w : ℝ, (n*d*y/x-2)*v^2 - 2*d*v*w + ((d*x/y-2)/n)*w^2 ≤ 0

lemma necessary (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hh : Nonpositive n x y d) :
    d*(n*y^2+x^2) ≤ 2*x*y := by
  have h := hh y (-x)
  have hp : 0 < n*y^2+x^2 := by positivity
  rw [← mul_le_mul_iff_left₀ hp]
  field_simp at h
  linarith only [h]

lemma bound (hn : 0 < n) (hx : 0 < x) (hy : 0 < y)
    (hh : Nonpositive n x y d) :
    d*Q n (x/(x+n*y)) ≤ 2 * P (x/(x+n*y)) := by
  have h := necessary hn hx hy hh
  unfold Q P
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h hn.le]

lemma price {u s : ℝ} (hu : Range n u) (hd : d*Q n u ≤ 2*P u)
    (he : s = (1+d)*A n u/(2*P u)) : s ≤ threshold n u := by
  have hp := hu.pp
  have hq := hu.qp
  rw [he,threshold]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hd hu.hi.le]

lemma tilt_identity (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (d : ℝ) :
    (1+d)*(x+n*y)*(1/x-1/y)/2 =
      (1+d)*A n (x/(x+n*y))/(2*P (x/(x+n*y))) := by
  have he : 1 - x/(x+n*y) = n*y/(x+n*y) := by field_simp; ring
  unfold P A
  rw [he]
  field_simp
  ring

/-- One strictly smaller tilted coefficient is impossible. The
hypotheses use the actual angular distribution and the quadratic form
on the first coordinate and the average of the other coordinates. -/
theorem no_outlier (k : ℕ) {z : ℝ} (hx : 0 < x) (hxy : x < y) (hz : 0 < z)
    (he : z = (1+d)*(x+((k:ℝ)+1)*y))
    (hc : mean (Angular.law k) (z*(1/x-1/y)/2) = x/(x+((k:ℝ)+1)*y))
    (hh : Nonpositive ((k:ℝ)+1) x y d) : False := by
  have hn : 0 < (k:ℝ)+1 := by positivity
  have hy := hx.trans hxy
  have hs := half_pos (mul_pos hz (sub_pos.mpr (one_div_lt_one_div_of_lt hx hxy)))
  have hu := (Angular.beta k).range hs
  have h := Angular.strict k hs
  rw [hc] at hu h
  apply h.not_ge
  apply price hu (bound hn hx hy hh)
  rw [he]
  exact tilt_identity hn hx hy d

end Subthree.Regular.Tilt
