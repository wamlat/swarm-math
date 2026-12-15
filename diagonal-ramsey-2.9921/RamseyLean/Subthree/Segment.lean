import Subthree.Slopes

/-! A scalar certificate, valid for every nonnegative pair of mark sizes. -/
noncomputable section
namespace Subthree.Poisson
open Real

structure Caps {t : ℝ} (c : Coeff t) (H ρ p : ℝ) : Prop where
  pos : 0 ≤ p
  low : c.β*(φ (H/c.β)-φ (c.v.val*H)) ≤ (1+p)*φ H
  high : c.C*(1+ρ*(1-c.q)) ≤ p

variable {x y z t s p q H ρ a : ℝ} {c : Coeff t} {d : Coeff s}

lemma from_threshold (ha : 0 < a) (hz : a ≤ z) (hr : a ≤ ρ*φ a) (hn : 0 ≤ ρ) :
    z ≤ ρ*φ z := by
  have hz' := ha.trans_le hz
  have hh := chord_exp (x := a) (A := z) hz' ha.le hz
    (by rw [div_mul_cancel₀ _ hz'.ne'])
  rw [← mul_div_assoc,le_div_iff₀ hz'] at hh
  have h : φ a*z ≤ φ z*a := by unfold φ; linarith only [hh]
  apply le_of_mul_le_mul_right _ ha
  linarith only [mul_le_mul_of_nonneg_left h hn, mul_le_mul_of_nonneg_right hr hz'.le]

lemma Caps.den (h : Caps c H ρ p) : 0 < 1+p := add_pos_of_pos_of_nonneg one_pos h.pos

lemma Caps.small (h : Caps c H ρ p) (k : Caps d H ρ q)
    (hH : 0 < H) (hs : d.up H/(1+q) ≤ c.down s/(1+p))
    (hx : 0 ≤ x) (hy : 0 ≤ y) (he : z = y+s*x) (hb : x+t*y ≤ z)
    (hz : z ≤ H) :
    c.inc x y z/(1+p)+d.inc y x z/(1+q) ≤ φ z := by
  have hxz : x ≤ z := (le_add_of_nonneg_right (mul_nonneg (c.vn.trans c.vt) hy)).trans hb
  have hn := hx.trans hxz
  have hu := endpoint c hH hn hz h.low
  have h₁ := (c.decrease hx hy hb d.rational.range he).trans hu
  have h₂ := d.increase hx hy he hxz hz hH
  have u : (c.inc x y z + c.down s*x*z)/(1+p) ≤ φ z :=
    (div_le_iff₀ h.den).mpr (by linarith only [h₁])
  have v := div_le_div_of_nonneg_right h₂ k.den.le
  simp only [div_eq_mul_inv] at u v hs ⊢
  linarith only [u,v,mul_le_mul_of_nonneg_right hs (mul_nonneg hx hn)]

lemma tail_bound (c : Coeff t) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : x+c.q*y ≤ z) : 0 ≤ c.tail x y z := by
  exact add_nonneg (sub_nonneg.mpr (φ_inc (add_nonneg hx (mul_nonneg c.qn hy)) h))
    (mul_nonneg c.hc (sub_nonneg.mpr (exp_le_exp.mpr h)))

lemma Caps.large (h : Caps c H ρ p) (d : Coeff s)
    (hx : 0 ≤ x) (hz : z ≤ ρ*φ z) (he : z = y+d.q*x) :
    c.tail x y z ≤ (1+p)*φ z := by
  have hu : c.q ≤ 1 := c.qt.trans c.rational.range.2
  have hv : d.q ≤ 1 := d.qt.trans d.rational.range.2
  have hq : c.q*z ≤ x+c.q*y := by
    have hh := (mul_le_of_le_one_right c.qn hv).trans hu
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hh hx]
  have hm := φ_nn (x+c.q*y)
  have hh : exp z-exp (x+c.q*y) ≤ (1+ρ*(1-c.q))*φ z := by
    unfold φ at hm hz ⊢
    linarith only [hm,hq,mul_le_mul_of_nonneg_left hz (sub_nonneg.mpr hu)]
  unfold Coeff.tail
  linarith only [hm,mul_le_mul_of_nonneg_left hh c.hc,mul_le_mul_of_nonneg_right h.high (φ_nn z)]

lemma Caps.corner (h : Caps c H ρ p) (d : Coeff s)
    (hx : 0 ≤ x) (hz : z ≤ ρ*φ z) (he : z = y+d.q*x) :
    c.tail x y z/(1+p)+d.tail y x z/(1+q) ≤ φ z := by
  have hu := h.large d hx hz he
  have hd : d.tail y x z = 0 := by unfold Coeff.tail; rw [he]; ring
  rw [hd,zero_div,add_zero]
  exact (div_le_iff₀ h.den).mpr (by rw [mul_comm]; exact hu)

end Subthree.Poisson
