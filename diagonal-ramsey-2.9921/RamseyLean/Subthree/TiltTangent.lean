import Subthree.NoOutlier

/-! A global supporting line for the angular threshold.
In the coordinate a = 1 - (n+1)u each of its rational terms has
an explicit quadratic remainder. -/
noncomputable section
namespace Subthree.Regular.Tilt
open Real MeasureTheory Filter Set
open scoped Topology

namespace Tangent

def F (n a : ℝ) := 1/(1-a) - n/(n+a) + 2*a/(n+a^2)
def D (n a : ℝ) := 1/(1-a)^2 + n/(n+a)^2 + 2*(n-a^2)/(n+a^2)^2
def first (a b : ℝ) := 1/((1-a)^2*(1-b))
def second (n a b : ℝ) := n/((n+a)^2*(n+b))
def third (n a b : ℝ) := 2*((2*a+b)*n - a^2*b)/((n+a^2)^2*(n+b^2))

variable {n a b : ℝ}

lemma reverse_bound (hn : 1 ≤ n) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    second n a b ≤ 1/((1+a)^2*(1+b)) := by
  have h := zero_lt_one.trans_le hn
  have hx := ha.1
  have hy := hb.1
  have hab : a*b ≤ 1 := (mul_le_of_le_one_left hy.le ha.2.le).trans hb.2.le
  have h₁ : n*((1+a)*(1+b)) ≤ (n+a)*(n+b) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hn) (sub_nonneg.mpr (hab.trans hn))]
  rw [second,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul h₁ (add_le_add_left hn a) (by positivity) (by positivity)]

lemma third_bound (hn : 1 ≤ n) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    third n a b ≤ 2*(2*a+b) := by
  have h := zero_lt_one.trans_le hn
  have hx := ha.1
  have hy := hb.1
  have hd : n ≤ (n+a^2)^2*(n+b^2) := by
    have h₁ : 1 ≤ n+a^2 := hn.trans (le_add_of_nonneg_right (sq_nonneg _))
    exact le_trans (le_add_of_nonneg_right (sq_nonneg b))
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ h₁))
  rw [third,div_le_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ 2*a+b),
    mul_nonneg (sq_nonneg a) hy.le]

lemma first_bound (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    2*(2*a+b) ≤ first a b - 1/((1+a)^2*(1+b)) := by
  have hx := ha.1
  have hy := hb.1
  have h₁ := sub_pos.mpr ha.2
  have h₂ := sub_pos.mpr hb.2
  have h₃ : (1-a^2)^2*(1-b^2) ≤ 1 := by
    have h₄ := pow_le_one₀ hx.le ha.2.le (n := 2)
    have h₅ := pow_le_one₀ hy.le hb.2.le (n := 2)
    exact (mul_le_of_le_one_left (sub_nonneg.mpr h₅)
      (pow_le_one₀ (sub_nonneg.mpr h₄) (sub_le_self _ (sq_nonneg _)))).trans
        (sub_le_self _ (sq_nonneg _))
  unfold first
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 2*a+b),
    mul_nonneg (sq_nonneg a) hy.le]


theorem support (hn : 1 ≤ n) (ha : a ∈ Ioo (0:ℝ) 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    F n a + D n a * (b-a) ≤ F n b := by
  have h := zero_lt_one.trans_le hn
  have hx := ha.1
  have hy := hb.1
  have h₁ := sub_pos.mpr ha.2
  have h₂ := sub_pos.mpr hb.2
  have he₁ : 1/(1-b) - 1/(1-a) - 1/(1-a)^2 * (b-a) =
      (b-a)^2 * first a b := by unfold first; field_simp; ring
  have he₂ : n/(n+b) - n/(n+a) + n/(n+a)^2 * (b-a) =
      (b-a)^2 * second n a b := by unfold second; field_simp; ring
  have he₃ : 2*b/(n+b^2) - 2*a/(n+a^2) - 2*(n-a^2)/(n+a^2)^2 * (b-a) =
      -(b-a)^2 * third n a b := by unfold third; field_simp; ring
  have hq : 0 ≤ first a b - second n a b - third n a b := by
    linarith only [first_bound ha hb,reverse_bound hn ha hb,third_bound hn ha hb]
  unfold F D
  linarith only [he₁,he₂,he₃,mul_nonneg (sq_nonneg (b-a)) hq]

variable {u v : ℝ}

lemma range (h : Range n u) : A n u ∈ Ioo (0:ℝ) 1 :=
  ⟨h.hi,sub_lt_self _ (mul_pos (by linarith only [h.hn]) h.lo)⟩

lemma formula (h : Range n u) : threshold n u = (n+1)/2 * F n (A n u) := by
  have ha := (range h).1
  have hn := zero_lt_one.trans_le h.hn
  have hu := h.lo
  have hc : 0 < 1-u := by linarith only [h.half]
  have hp := h.pp
  have hq := h.qp
  have h₁ : 1-A n u = (n+1)*u := by unfold A; ring
  have h₂ : n+A n u = (n+1)*(1-u) := by unfold A; ring
  have h₃ : n+(A n u)^2 = (n+1)*Q n u := by unfold A Q; ring
  rw [threshold,F,h₁,h₂,h₃,P]
  field_simp
  unfold A
  ring

def slopeAt (n u : ℝ) := -((n+1)^2/2) * D n (A n u)

theorem line (hu : Range n u) (hv : Range n v) :
    threshold n u + slopeAt n u * (v-u) ≤ threshold n v := by
  have h := mul_le_mul_of_nonneg_left (support hu.hn (range hu) (range hv))
    (show 0 ≤ (n+1)/2 by linarith only [hu.hn])
  rw [formula hu,formula hv,slopeAt]
  rw [show A n v - A n u = -(n+1)*(v-u) by unfold A; ring] at h
  linarith only [h]

end Tangent

theorem angular_line (k : ℕ) {s u : ℝ} (hu : Range ((k:ℝ)+1) u) (hs : 0 < s) :
    threshold ((k:ℝ)+1) u +
      Tangent.slopeAt ((k:ℝ)+1) u * (mean (Angular.law k) s - u) < s :=
  (Tangent.line hu ((Angular.beta k).range hs)).trans_lt (Angular.strict k hs)

end Subthree.Regular.Tilt
