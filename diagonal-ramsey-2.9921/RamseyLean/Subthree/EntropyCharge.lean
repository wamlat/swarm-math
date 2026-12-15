import Subthree.Bridge
import Subthree.ExpBounds

/-! The deletion fee decreases with the initial density. This gives
a single certified price for a whole interval of limiting densities. -/
namespace Subthree.Numeric
open Real
noncomputable section

def ratio (d t : ℝ) := 1+t*(1-d)/d

lemma ratio_id {d : ℝ} (hd : 0 < d) (t : ℝ) :
    d*ratio d t = d+(1-d)*t := by
  unfold ratio
  rw [mul_add, mul_div_cancel₀ _ hd.ne']
  ring

lemma ratio_pos {d t : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (ht : 0 ≤ t) :
    0 < ratio d t :=
  add_pos_of_pos_of_nonneg one_pos
    (div_nonneg (mul_nonneg ht (sub_nonneg.mpr hd')) hd.le)

lemma relative {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x-y ≤ x*(log x-log y) := by
  have h := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hy hx)) hx.le
  rw [log_div hy.ne' hx.ne',mul_sub x (y/x),mul_div_cancel₀ _ hx.ne'] at h
  linarith only [h]

lemma J_mono {p d t : ℝ} (hp : 0 < p) (hd : p ≤ d) (hu : d ≤ 1)
    (ht : 0 ≤ t) (ht' : t < 1) : J d t ≤ J p t := by
  have h := ratio_pos (hp.trans_le hd) hu ht
  have h₁ := mul_le_mul_of_nonneg_left
    (relative (ratio_pos hp (hd.trans hu) ht) h) hp.le
  have h₂ := mul_le_mul_of_nonneg_left (relative (sub_pos.mpr ht') h) (sub_nonneg.mpr hd)
  have hh : p*ratio p t + (d-p)*(1-t) = d*ratio d t := by
    rw [ratio_id hp,ratio_id (hp.trans_le hd)]
    ring
  unfold J
  rw [← ratio_id hp,← ratio_id (hp.trans_le hd)]
  change d*ratio d t*log (ratio d t)+_ ≤ p*ratio p t*log (ratio p t)+_
  linarith only [h₁,h₂,hh,congrArg (· * log (ratio d t)) hh]

lemma J_nn {d t : ℝ} (hd : 0 < d) (hu : d ≤ 1) (ht : 0 ≤ t) (ht' : t < 1) :
    0 ≤ J d t := by
  simpa [J] using J_mono hd hu le_rfl ht ht'

end

structure Logs where
  plus : ℕ
  minus : ℕ

namespace Logs

def tilt (p t : Q) := 1+t*(1-p)/p

def ok (l : Logs) (p t : Q) :=
  (tilt p t).le (fix l.plus).elo && ((1-t)*(fix l.minus).ehi).le 1

def upper (l : Logs) (p t : Q) :=
  (p+(1-p)*t)*fix l.plus - (1-p)*(1-t)*fix l.minus

lemma sound {p t : Q} {l : Logs} (h : l.ok p t = true)
    (hp : 0 < p.v) (hp' : p.v ≤ 1) (ht : t.v < 1) :
    J p.v t.v ≤ (l.upper p t).v := by
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp h
  have h₁ := (Q.le_iff.mp x).trans (Q.elo_ok _)
  have h₂ := Q.le_iff.mp y
  have ep : (1-p).v = 1-p.v := by rw [Q.sub (by simpa using hp'),Q.one]
  have et : (1-t).v = 1-t.v := by rw [Q.sub (by simpa using ht.le),Q.one]
  rw [tilt,Q.add,Q.one,Q.div,Q.mul,ep] at h₁
  rw [Q.mul,et,Q.one] at h₂
  have hl := (log_le_iff_le_exp (ratio_pos hp hp' t.nn)).mpr h₁
  have hr : log (1-t.v) ≤ -(fix l.minus).v := by
    rw [log_le_iff_le_exp (sub_pos.mpr ht),exp_neg,← one_div,le_div_iff₀ (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left (Q.ehi_ok _) (sub_nonneg.mpr ht.le)).trans h₂
  unfold upper
  apply le_trans _ (Q.sub_bound _ _)
  rw [Q.mul,Q.add,Q.mul,ep,Q.mul,Q.mul,ep,et]
  unfold J
  unfold ratio at hl
  exact (add_le_add (mul_le_mul_of_nonneg_left hl
    (add_nonneg hp.le (mul_nonneg (sub_nonneg.mpr hp') t.nn)))
    (mul_le_mul_of_nonneg_left hr (mul_nonneg (sub_nonneg.mpr hp') (sub_nonneg.mpr ht.le)))).trans_eq
      (by ring)

end Logs
end Subthree.Numeric
