import Subthree.TiltEquation

/-! Control the moving threshold using the mean as a function of the
tilt. This avoids taking the inverse of the tilted mean. -/
noncomputable section
namespace Subthree.Regular.Tilt
open Real MeasureTheory Filter Set
open scoped Topology

def C (n u : ℝ) := Q n u/(2*(P u)^2)+(n+1)/Q n u-2*(A n u)^2/(Q n u)^2

namespace Range
variable {n u s : ℝ} (h : Range n u)
include h

lemma half : u < 1/2 := by
  have ha := h.hi
  unfold A at ha
  nlinarith only [ha,mul_le_mul_of_nonneg_right h.hn h.lo.le]

lemma pp : 0 < P u := mul_pos h.lo (by linarith only [h.half])

lemma qp : 0 < Q n u := by
  unfold Q
  have hn := h.hn
  have hu := h.lo
  positivity

lemma gap : (n+1)*P u < Q n u := by
  have he : Q n u-(n+1)*P u = A n u * (1-2*u) := by unfold Q P A; ring
  exact sub_pos.mp (he.symm ▸ mul_pos h.hi (show 0 < 1-2*u by linarith only [h.half]))

lemma sq : (A n u)^2 ≤ Q n u := by
  have he : Q n u-(A n u)^2 = n*u*(1+A n u) := by unfold Q A; ring
  apply sub_nonneg.mp
  rw [he]
  exact mul_nonneg (mul_nonneg (zero_le_one.trans h.hn) h.lo.le) (by linarith only [h.hi])

lemma lower : 0 ≤ C n u := by
  have hp := h.pp
  have hq := h.qp
  have hh : 2*(A n u)^2/(Q n u)^2 ≤ (n+1)/Q n u := by
    field_simp
    linarith only [h.sq,mul_le_mul_of_nonneg_right h.hn hq.le]
  unfold C
  exact sub_nonneg.mpr (hh.trans (le_add_of_nonneg_left (by positivity)))

lemma upper : C n u < (Q n u+2*P u)/(2*(P u)^2) := by
  have hp := h.pp
  have hq := h.qp
  have hh : (n+1)/Q n u < 1/P u := (div_lt_div_iff₀ hq hp).mpr (by rw [one_mul]; exact h.gap)
  unfold C
  refine (sub_le_self _ (by positivity)).trans_lt ?_
  exact (add_lt_add_right hh _).trans_eq (by field_simp)

lemma limit (hs : 0 < s) (hx : s ≤ threshold n u) :
    speed n u s ≤ 2*(P u)^2/(Q n u+2*P u) := by
  have hp := h.pp
  have hq := h.qp
  unfold threshold at hx
  unfold speed
  field_simp at hx ⊢
  linarith only [hx]

lemma gain (hs : 0 < s) (hx : s ≤ threshold n u) :
    0 < 1 - C n u * speed n u s := by
  have hp := h.pp
  have hq := h.qp
  apply sub_pos.mpr
  refine (mul_le_mul_of_nonneg_left (h.limit hs hx) h.lower).trans_lt ?_
  refine (mul_lt_mul_of_pos_right h.upper (show 0 < 2*(P u)^2/(Q n u+2*P u)
    by positivity)).trans_eq ?_
  field_simp

end Range
end Subthree.Regular.Tilt
