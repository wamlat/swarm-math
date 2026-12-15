import Subthree.ExactFraction

/-! Integer arithmetic at a common denominator. The exponential
polynomial is used with two different range reductions. -/
namespace Subthree.Regular
open Real Finset Numeric

namespace Enclose

def E : ℕ := 10^24
def D : ℕ := 4*E

noncomputable def val (x : ℕ) : ℝ := (x:ℝ)/E

lemma base : 0 < (E:ℝ) := by norm_num [E]
lemma dpos : 0 < (D:ℝ) := by norm_num [D,E]
lemma nn (x) : 0 ≤ val x := div_nonneg (Nat.cast_nonneg _) base.le
lemma mono {a b : ℕ} (h : a ≤ b) : val a ≤ val b :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) base.le

@[simp]
lemma val_zero : val 0 = 0 := by simp [val]
@[simp]
lemma val_base : val E = 1 := div_self base.ne'

lemma plus (a b) : val (a+b) = val a + val b := by simp only [val,Nat.cast_add,add_div]
lemma minus {a b} (h : b ≤ a) : val (a-b) = val a - val b := by
  simp only [val,Nat.cast_sub h,sub_div]

def poly (x : ℕ) : ℕ :=
  479001600*D^12 + x*(479001600*D^11 + x*(239500800*D^10 + x*(79833600*D^9 + x*(19958400*D^8 + x*(3991680*D^7 + x*(665280*D^6 + x*(95040*D^5 + x*(11880*D^4 + x*(1320*D^3 + x*(132*D^2 + x*(12*D^1 + x*(1))))))))))))
def den := 479001600*D^12
def upPoly (x : ℕ) := poly x * (169*D) + 14*x^13
def upDen := den * (169*D)

lemma den_pos : 0 < (den:ℝ) := by norm_num [den,D,E]
lemma upDen_pos : 0 < (upDen:ℝ) := by norm_num [upDen,den,D,E]

set_option maxHeartbeats 1800000

lemma val_div (x : ℕ) : val x/4 = (x:ℝ)/D := by
  rw [val,div_div,D,Nat.cast_mul,Nat.cast_ofNat,mul_comm]

noncomputable def H (d x : ℝ) : ℝ :=
  479001600*d^12 + x*(479001600*d^11 + x*(239500800*d^10 + x*(79833600*d^9 + x*(19958400*d^8 + x*(3991680*d^7 + x*(665280*d^6 + x*(95040*d^5 + x*(11880*d^4 + x*(1320*d^3 + x*(132*d^2 + x*(12*d^1 + x*(1))))))))))))

lemma horner (x d : ℝ) (hd : 0 < d) :
    H d x / (479001600*d^12) = H 1 (x/d) / 479001600 := by
  unfold H
  field_simp

lemma expansion (x : ℝ) :
    H 1 x / 479001600 = ∑ j ∈ range 13, x^j/(j.factorial:ℝ) := by
  norm_num [H,sum_range_succ,Nat.factorial]
  ring

lemma polynomial (x : ℕ) :
    (poly x:ℝ)/den = ∑ j ∈ range 13, (val x/4)^j/(j.factorial:ℝ) := by
  rw [val_div,← expansion,← horner _ _ dpos]
  unfold poly den H
  push_cast
  rfl

lemma lower_poly (x : ℕ) : (poly x:ℝ)/den ≤ exp (val x/4) := by
  rw [polynomial]
  exact Real.sum_le_exp_of_nonneg (div_nonneg (nn _) (by norm_num)) _

lemma upper_poly {x : ℕ} (hx : x ≤ D) : exp (val x/4) ≤ (upPoly x:ℝ)/upDen := by
  have hv := nn x
  have hh : val x/4 ≤ 1 := by
    have h := mono hx
    norm_num [val,D,E] at h ⊢
    linarith only [h]
  have h := Real.exp_bound' (x := val x/4) (by positivity) hh (n := 13) (by decide)
  rw [← polynomial] at h
  apply h.trans_eq
  rw [val_div]
  have hd := dpos
  simp only [upPoly,upDen,den,Nat.cast_add,Nat.cast_mul,Nat.cast_pow]
  generalize (poly x:ℝ) = z
  generalize (D:ℝ) = d at hd ⊢
  norm_num [Nat.factorial]
  field_simp
  ring

end Enclose
end Subthree.Regular
