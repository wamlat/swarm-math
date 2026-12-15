import Subthree.PowerRatio

/-! The two slope comparisons in (54.5) follow from supporting lines
of the exponential, without differentiating a moving maximum. -/
noncomputable section
namespace Subthree.Poisson
open Real

lemma φ_tangent (x y : ℝ) : (y-x)*(exp x-1) ≤ φ y-φ x := by
  have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (y-x)) (exp_pos x).le
  rw [← exp_add,show x+(y-x)=y by ring] at hh
  unfold φ
  linarith only [hh]

lemma φ_lower {x y z : ℝ} (hx : z ≤ x) (hy : x ≤ y) :
    (y-x)*z ≤ φ y-φ x :=
  (mul_le_mul_of_nonneg_left (hx.trans (by linarith [add_one_le_exp x]))
    (sub_nonneg.mpr hy)).trans (φ_tangent x y)

lemma φ_upper {x y z : ℝ} (hx : x ≤ y) (hy : exp y-1 ≤ z) :
    φ y-φ x ≤ (y-x)*z := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hx))
  linarith only [φ_tangent y x]

lemma chord_exp {x A z H : ℝ} (hH : 0 < H) (hz : 0 ≤ z) (h : z ≤ H)
    (hx : x ≤ z/H*A) : exp x-1 ≤ z*((exp A-1)/H) := by
  have ht : z/H ≤ 1 := (div_le_one hH).mpr h
  have he : exp (z/H*A+(1-z/H)*0) ≤ z/H*exp A+(1-z/H)*exp 0 :=
    convexOn_exp.2 (Set.mem_univ A) (Set.mem_univ 0)
      (div_nonneg hz hH.le) (sub_nonneg.mpr ht) (by ring)
  rw [mul_zero,add_zero,exp_zero] at he
  apply (sub_le_sub (exp_le_exp.mpr hx) le_rfl).trans
  apply (sub_le_sub he le_rfl).trans
  exact le_of_eq (by ring)

namespace Coeff
variable {t s H x y z p : ℝ} (c : Coeff t)

def down (s : ℝ) := 1-c.β + c.β*(1-c.v.val*s)*c.v.val
def highPoint (H : ℝ) := H+(1-c.β)*t*H/c.β
def up (H : ℝ) := ((1-c.β)*t+c.β*(t-c.v.val))*((exp (c.highPoint H)-1)/H)

lemma decrease (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+t*y ≤ z)
    (hs : s ∈ Set.Icc (0:ℝ) 1) (he : z = y+s*x) :
    c.inc x y z + c.down s*x*z ≤ c.β*(φ (z/c.β) - φ (c.v.val*z)) := by
  have he₁ : z/c.β - c.star x z = (1-c.β)*x/c.β := by unfold star; ring
  have ha := c.high (show x ≤ z from (le_add_of_nonneg_right
    (mul_nonneg (c.vn.trans c.vt) hy)).trans h)
  have hb : c.star x z ≤ z/c.β :=
    sub_nonneg.mp (he₁.symm ▸ div_nonneg (mul_nonneg (sub_nonneg.mpr c.top) hx) c.pos.le)
  have hc : (c.v.val:ℝ)*z ≤ x+c.v.val*y := by
    have hh : (c.v.val:ℝ)*s ≤ 1 :=
      (mul_le_of_le_one_right c.vn hs.2).trans (rational_range _).2
    rw [he]
    linarith only [mul_le_mul_of_nonneg_right hh hx]
  have h₁ := φ_lower ha hb
  rw [he₁] at h₁
  have h₂ := φ_lower le_rfl hc
  have hd := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) c.pos.le
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ c.pos.ne'] at hd
  unfold inc down
  linarith only [hd,congrArg (fun a => c.β * c.v.val * (c.v.val*z) * a) he]

lemma increase (hx : 0 ≤ x) (hy : 0 ≤ y) (he : z = y+t*x)
    (hxz : x ≤ z) (hz : z ≤ H) (hH : 0 < H) : c.inc y x z ≤ c.up H*x*z := by
  have ht := c.vn.trans c.vt
  have ha : y ≤ z := he.symm ▸ le_add_of_nonneg_right (mul_nonneg ht hx)
  have hn := hy.trans ha
  have hb := c.high ha
  have hd : c.star y z-z = (1-c.β)*t*x/c.β := by
    unfold star
    rw [he]
    have := c.pos
    field_simp
    ring
  have hs : c.star y z ≤ z/H*c.highPoint H := by
    rw [show z/H*c.highPoint H = z+(1-c.β)*t*z/c.β by unfold highPoint; field_simp]
    linarith only [hd,div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hxz (mul_nonneg (sub_nonneg.mpr c.top) ht)) c.pos.le]
  have hu := chord_exp hH hn hz hs
  have hv := (c.below (x := y) hx).trans he.ge
  have h₁ := φ_upper hb hu
  have h₂ := φ_upper hv ((sub_le_sub (exp_le_exp.mpr hb) le_rfl).trans hu)
  rw [hd] at h₁
  have hh := mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) c.pos.le
  rw [mul_add,mul_add c.β,← mul_assoc c.β (_ / c.β),mul_div_cancel₀ _ c.pos.ne'] at hh
  unfold inc up
  linarith only [hh,congrArg (fun a => c.β*(z*((exp (c.highPoint H)-1)/H))*a) he]

end Coeff
end Subthree.Poisson
