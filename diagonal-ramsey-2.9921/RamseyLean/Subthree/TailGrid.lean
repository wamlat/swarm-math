import Subthree.GammaCurve
import Subthree.Bell

/-! A uniform upper bound for the coefficients of all gamma shapes
with inverse square root at most 1/8. Both ends of every interval are
permitted, including the endpoint for rank 128. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set

namespace Mesh

def lo (i : ℕ) := (i:ℝ)/1024
def hi (i : ℕ) := ((i:ℝ)+1)/1024

variable {a p : ℝ} {i : ℕ}

lemma cover (ha : 0 ≤ a) (hb : a ≤ 1/8) :
    ∃ i : ℕ, i < 128 ∧ lo i ≤ a ∧ a ≤ hi i := by
  let i := ⌊1024*a⌋₊
  have hl : (i:ℝ) ≤ 1024*a := Nat.floor_le (by positivity)
  by_cases h : i < 128
  · have hu : 1024*a < (i:ℝ)+1 := Nat.lt_floor_add_one _
    refine ⟨i,h,?_,?_⟩
    · unfold lo
      linarith only [hl]
    · unfold hi
      linarith only [hu]
  · have h' : (128:ℝ) ≤ i := by exact_mod_cast le_of_not_gt h
    refine ⟨127,by decide,?_,?_⟩ <;> norm_num [lo,hi] <;> linarith

lemma edge (i : ℕ) : 0 < hi i := by unfold hi; positivity
lemma start (i : ℕ) : 0 ≤ lo i := by unfold lo; positivity

lemma affine {l x r : ℝ} (hl : l ≤ x) (hr : x ≤ r) (y : ℝ) :
    x*y ≤ max (l*y) (r*y) := by
  rcases le_total y 0 with h|h
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_right hl h)
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hr h)

def poly (i : ℕ) (z : ℝ) :=
  let q := z^2/24-1/9
  1 + max (lo i*z) (hi i*z)/3 + max ((lo i)^2*q) ((hi i)^2*q)

lemma dominate (hl : lo i ≤ a) (hr : a ≤ hi i) (z : ℝ) :
    Barrier.P a z ≤ poly i z := by
  have hu := affine hl hr z
  have hv := affine (pow_le_pow_left₀ (start i) hl 2)
    (pow_le_pow_left₀ ((start i).trans hl) hr 2) (z^2/24-1/9)
  unfold Barrier.P poly
  dsimp only
  linarith only [hu,hv]

def bound (b : Bell) (p : ℝ) (i : ℕ) := b.ϕ p / p * poly i (b.z p)

theorem ratio (b : Bell) (u : GammaData a) (ha : a ≤ 1/8)
    (hp : p ∈ Ioo (0:ℝ) 1) (hl : lo i ≤ a) (hr : a ≤ hi i) :
    u.theta p / a ≤ bound b p i := by
  have hn := u.pos
  have ha' : a^2 ≤ 1/3 := by nlinarith only [hn,ha]
  have h := (b.bound ha' u.equation ⟨hp.1.le,hp.2.le⟩).trans
    (mul_le_mul_of_nonneg_left (dominate hl hr _) (b.pos _ hp).le)
  unfold GammaData.theta bound
  rw [div_right_comm,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h hp.1.le

end Mesh
end Subthree.Regular
