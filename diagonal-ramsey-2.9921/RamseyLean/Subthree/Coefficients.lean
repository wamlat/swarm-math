import Subthree.Direct

/-! Markwise interpolation, with scalar data for one colour. The
coefficients do not depend on the window or the law. -/
noncomputable section
namespace Subthree.Poisson
open Ramsey Real MeasureTheory

structure Coeff (t : ℝ) where
  rational : RationalTest t
  v : Ratio
  r : Ratio
  β : ℝ
  pos : 0 < β
  top : β ≤ 1
  vt : (v.val : ℝ) ≤ t
  mix : t = β*(v.val:ℝ) + (1-β)*(r.val:ℝ)
  C : ℝ
  hc : 0 ≤ C

variable {t : ℝ}

namespace Coeff
variable (c : Coeff t)

def q := c.β * (c.v.val:ℝ)
def star (x z : ℝ) := (z-(1-c.β)*x)/c.β
def inc (x y z : ℝ) := c.β * (φ (c.star x z) - φ (x+c.v.val*y))
def tail (x y z : ℝ) :=
  φ z - φ (x+c.q*y) + c.C*(exp z-exp (x+c.q*y))

lemma vn : 0 ≤ (c.v.val:ℝ) := (rational_range c.v).1
lemma qn : 0 ≤ c.q := mul_nonneg c.pos.le c.vn
lemma qt : c.q ≤ t :=
  (mul_le_of_le_one_left c.vn c.top).trans c.vt

lemma balance (x z : ℝ) : c.β*c.star x z + (1-c.β)*x = z := by
  unfold star
  rw [mul_div_cancel₀ _ c.pos.ne']
  ring

lemma high {x z : ℝ} (h : x ≤ z) : z ≤ c.star x z := by
  rw [star,le_div_iff₀ c.pos]
  nlinarith [c.top]

lemma below {x y : ℝ} (hy : 0 ≤ y) : x+c.v.val*y ≤ x+t*y :=
  add_le_add le_rfl (mul_le_mul_of_nonneg_right c.vt hy)

lemma positive {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : x+t*y ≤ z) :
    0 ≤ c.inc x y z := by
  have hb := (c.below hy (x := x)).trans h
  have hn := mul_nonneg c.vn hy
  exact mul_nonneg c.pos.le (sub_nonneg.mpr
    (φ_inc (add_nonneg hx hn) (hb.trans (c.high (by linarith)))))

lemma useful {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    φ z - φ (x+t*y) ≤ c.inc x y z := by
  have h₁ := φ_inc hx (le_add_of_nonneg_right (mul_nonneg (c.vn.trans c.vt) hy))
  have h₂ := φ_inc (add_nonneg hx (mul_nonneg c.vn hy)) (c.below hy)
  have hs : exp (c.β*c.star x z+(1-c.β)*x) ≤
      c.β*exp (c.star x z)+(1-c.β)*exp x :=
    convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) c.pos.le (sub_nonneg.mpr c.top) (by ring)
  rw [c.balance] at hs
  unfold inc φ
  unfold φ at h₁ h₂
  linarith only [hs,c.balance x z,mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr c.top),
    mul_le_mul_of_nonneg_left h₂ c.pos.le]

end Coeff

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]

structure Rates (a : Model Ω M) (j : Bool) (c : Coeff t) (ρ m W P : ℝ) where
  L : ℝ
  N : ℝ
  first : a.cost (.deleted j c.v.val) ≤ exp L
  second : a.cost (.mixed j c.r.val) ≤ exp N
  hw : 0 < W
  hp : W*exp (c.β*L+(1-c.β)*N) ≤ P
  fallback : W*a.cost (.deleted j t)*exp ((t-c.q)*ρ*m) ≤ P*(1+c.C)

structure Region (B : Window Ω M) (a : Model Ω M) (j : Bool) (c : Coeff t)
    (D : M → ℝ) (S : Set M) (ρ : ℝ) : Prop where
  localData : Local B a
  pos : 0 ≤ ρ
  bdd : Bdd B D
  meas : MeasurableSet S
  small : ∀ i ∈ S, a.B j t i ≤ D i
  large : ∀ i ∉ S, a.B j c.q i ≤ D i
  tail : ∀ i ∉ S, a.jump (!j) i ≤ ρ * mass D i

end Subthree.Poisson
