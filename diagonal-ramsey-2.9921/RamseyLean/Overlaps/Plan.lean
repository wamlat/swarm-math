module

public import Overlaps.Tests

/-! Real parameters and convex interpolation of the entropy costs. -/

@[expose] public section
noncomputable section
namespace Overlaps.Cert
open Bounds Cost Real

def x (j : ℕ) := coordinate j
def F (j : ℕ) := val (ordinate j)

def supports (u a b : ℝ) := ∀ j ∈ indices, u*F j ≤ x j*a + (1-x j)*b
def margin (w u a b c e l f : ℝ) :=
  (1+w+u)*f - ((1-l)*(a+e) + l*(b+c))

structure Setting where
  q : Profile
  w : ℝ
  u : ℝ
  r : ℝ
  hw : 0 < w
  hu : 0 ≤ u
  hr : 0 < r
  hr' : r < 1
  ht : q.tilt ≤ 1
  second : ∀ y : ℝ, (u = 0 → y = 0) → y ∈ q.second

structure Plan (s : Setting) where
  p : ℝ
  z : ℝ
  a : ℝ
  b : ℝ
  c : ℝ
  e : ℝ
  hp : 0 < p
  hp' : p < 1
  hz : 0 < z
  hz' : z < 1
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  he : 0 ≤ e
  red : entropy p 1 + s.u*entropy z s.q.tilt + s.w*(psi s.q.height - log s.r) < a
  blue : entropy p s.q.tilt + s.u*entropy z 1 +
      s.w*(psi (s.q.tilt*s.q.height) - log (1-s.r)) < c
  sup1 : supports 1 a b
  sup2 : supports s.u c e

namespace Plan
variable {s : Setting} (P : Plan s)
def fits (d : ℝ) := P.p < d ∧ (0 < s.u → P.z < 1-d)
def slack (l f : ℝ) := margin s.w s.u P.a P.b P.c P.e l f
def ends (i : ℕ) := 0 < P.slack (x i) (F i) ∧ 0 < P.slack (x (i+1)) (F (i+1))
end Plan

lemma weak_mix {v a b c d : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ha : a ≤ c) (hb : b ≤ d) : mix a b v ≤ mix c d v :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr hv')) (mul_le_mul_of_nonneg_left hb hv)

lemma strong_mix {v a b c d : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (ha : a < c) (hb : b < d) : mix a b v < mix c d v := by
  rcases hv.eq_or_lt with h|h
  · simpa [← h,mix] using ha
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr hv'))
    (mul_lt_mul_of_pos_left hb h)

lemma mix_const (c v : ℝ) : mix c c v = c := by unfold mix; ring

lemma mix_pos {v a b : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (ha : 0 < a) (hb : 0 < b) :
    0 < mix a b v := (mix_const 0 v).symm.trans_lt (strong_mix hv hv' ha hb)

lemma mix_nn {v a b : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ mix a b v := (mix_const 0 v).symm.le.trans (weak_mix hv hv' ha hb)

lemma mix_lt {v a b c : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) (ha : a < c) (hb : b < c) :
    mix a b v < c := (strong_mix hv hv' ha hb).trans_eq (mix_const _ _)

lemma rel_line {p z r : ℝ} (hp : 0 < p) (hz : 0 < z) (hr : 0 < r) :
    z*(log r+1)-r*p ≤ z*log (z/p) := by
  have h := Real.log_le_sub_one_of_pos (div_pos (mul_pos hr hp) hz)
  rw [Real.log_div (by positivity) hz.ne', Real.log_mul hr.ne' hp.ne'] at h
  have h' := mul_le_mul_of_nonneg_left h hz.le
  rw [mul_sub z (_ / _) 1, mul_div_cancel₀ _ hz.ne'] at h'
  rw [Real.log_div hz.ne' hp.ne']
  linarith only [h']

lemma success_pos {p t : ℝ} (hp : 0 < p) (hp' : p < 1) (ht : 0 ≤ t) : 0 < success p t :=
  add_pos_of_pos_of_nonneg hp (mul_nonneg (sub_nonneg.mpr hp'.le) ht)

lemma entropy_mix {v p q t : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)
    (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < 1) (ht : 0 ≤ t) :
    entropy (mix p q v) t ≤ mix (entropy p t) (entropy q t) v := by
  have hm := mix_pos hv hv' hp hq
  have hm' := mix_lt hv hv' hp' hq'
  have h := div_pos (success_pos hm hm' ht) hm
  have H := weak_mix hv hv'
    (rel_line hp (success_pos hp hp' ht) h) (rel_line hq (success_pos hq hq' ht) h)
  rw [entropy_eq hm,entropy_eq hp,entropy_eq hq]
  have hr := div_mul_cancel₀ (success (mix p q v) t) hm.ne'
  unfold success mix at H hr ⊢
  linarith only [H,hr]

namespace Plan
variable {s : Setting} (P Q : Plan s) {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1)

def blend (hv : 0 ≤ v) (hv' : v ≤ 1) : Plan s where
  p := mix P.p Q.p v
  z := mix P.z Q.z v
  a := mix P.a Q.a v
  b := mix P.b Q.b v
  c := mix P.c Q.c v
  e := mix P.e Q.e v
  hp := mix_pos hv hv' P.hp Q.hp
  hp' := mix_lt hv hv' P.hp' Q.hp'
  hz := mix_pos hv hv' P.hz Q.hz
  hz' := mix_lt hv hv' P.hz' Q.hz'
  ha := mix_nn hv hv' P.ha Q.ha
  hb := mix_nn hv hv' P.hb Q.hb
  hc := mix_nn hv hv' P.hc Q.hc
  he := mix_nn hv hv' P.he Q.he
  red := by
    have ha := entropy_mix hv hv' P.hp P.hp' Q.hp Q.hp' zero_le_one
    have hb := mul_le_mul_of_nonneg_left
      (entropy_mix hv hv' P.hz P.hz' Q.hz Q.hz' s.q.tilt_pos.le) s.hu
    have hc := strong_mix hv hv' P.red Q.red
    unfold mix at ha hb hc ⊢
    linarith only [ha,hb,hc]
  blue := by
    have ha := entropy_mix hv hv' P.hp P.hp' Q.hp Q.hp' s.q.tilt_pos.le
    have hb := mul_le_mul_of_nonneg_left
      (entropy_mix hv hv' P.hz P.hz' Q.hz Q.hz' zero_le_one) s.hu
    have hc := strong_mix hv hv' P.blue Q.blue
    unfold mix at ha hb hc ⊢
    linarith only [ha,hb,hc]
  sup1 := by
    intro j hj
    have h := weak_mix hv hv' (P.sup1 j hj) (Q.sup1 j hj)
    unfold mix at h ⊢
    linarith only [h]
  sup2 := by
    intro j hj
    have h := weak_mix hv hv' (P.sup2 j hj) (Q.sup2 j hj)
    unfold mix at h ⊢
    linarith only [h]

include hv hv' in
lemma blend_fits {d e : ℝ} (a : P.fits d) (b : Q.fits e) :
    (P.blend Q hv hv').fits (mix d e v) := by
  refine ⟨strong_mix hv hv' a.1 b.1, fun h => ?_⟩
  change mix P.z Q.z v < _
  rw [show 1 - mix d e v = mix (1-d) (1-e) v by unfold mix; ring]
  exact strong_mix hv hv' (a.2 h) (b.2 h)

include hv hv' in
lemma blend_ends {i : ℕ} (a : P.ends i) (b : Q.ends i) : (P.blend Q hv hv').ends i := by
  have h (l f : ℝ) : (P.blend Q hv hv').slack l f = mix (P.slack l f) (Q.slack l f) v := by
    simp only [slack,margin,blend,mix]
    ring
  unfold ends
  rw [h,h]
  exact ⟨mix_pos hv hv' a.1 b.1,mix_pos hv hv' a.2 b.2⟩

lemma inside {i : ℕ} (a : P.ends i) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 < P.slack (mix (x i) (x (i+1)) v) (mix (F i) (F (i+1)) v) := by
  have h := mix_pos hv hv' a.1 a.2
  unfold slack margin mix at h ⊢
  linarith only [h]

end Plan
end Overlaps.Cert
