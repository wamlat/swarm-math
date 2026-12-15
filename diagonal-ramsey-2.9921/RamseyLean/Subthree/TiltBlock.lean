import Subthree.TiltMixture

/-! A two-dimensional Hessian test complementary to the lower
bound from a mixture of angular laws. -/
noncomputable section
namespace Subthree.Regular.Tilt
open Real MeasureTheory Filter Set
open scoped Topology

def excess (n x y L B : ℝ) := (x^2*B+n*y*L)/(x+n*y)^2

/-- L is d times the sum of all positive weights. B is the
diagonal entry of the chosen coordinate plus d+2. -/
structure Block (n x y d L B : ℝ) : Prop where
  lower : L ≤ B*x
  alone : 2 < B → L = B*x
  full : 0 < L → d*(x+n*y) ≤ L
  neg : ∀ v w : ℝ, (B-d-2)*v^2 - 2*d*v*w + (L/(n*y)-d-2/n)*w^2 ≤ 0

namespace Block
variable {n x y d L B : ℝ} (h : Block n x y d L B)
include h

lemma small (hn : 0 < n) (hx : 0 < x) (hy : x < y) (hb : B ≤ 2) :
    excess n x y L B * (n*y^2+x^2) ≤ 2*x*y := by
  have hy' := hx.trans hy
  have hl : L ≤ 2*x := h.lower.trans (mul_le_mul_of_nonneg_right hb hx.le)
  have he : excess n x y L B ≤ 2*x/(x+n*y) := by
    unfold excess
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg x),
      mul_le_mul_of_nonneg_left hl (mul_pos hn hy').le]
  refine (mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ n*y^2+x^2)).trans ?_
  field_simp
  linarith only [mul_lt_mul_of_pos_left hy hx]

lemma restricted (hn : 0 < n) (hx : 0 < x) (hy : 0 < y) (hb : 2 < B) :
    Nonpositive n x y (L/(x+n*y)) := by
  have hl := h.alone hb
  have hd : d ≤ L/(x+n*y) := (le_div_iff₀ (by positivity)).mpr
    (h.full (by rw [hl]; positivity))
  let e := L/(x+n*y)
  have hd₁ : n*e*y/x-2 = B-d-2-(e-d) := by
    unfold e
    rw [hl]
    field_simp
    ring
  have hd₂ : (e*x/y-2)/n = L/(n*y)-d-2/n-(e-d) := by
    unfold e
    field_simp
    ring
  intro v w
  change (n*e*y/x-2)*v^2 - 2*e*v*w + ((e*x/y-2)/n)*w^2 ≤ 0
  rw [hd₁,hd₂]
  have hp : 0 ≤ e-d := sub_nonneg.mpr hd
  linarith only [h.neg v w,mul_nonneg hp (sq_nonneg (v+w))]

theorem cap (hn : 0 < n) (hx : 0 < x) (hy : x < y) :
    excess n x y L B * (n*y^2+x^2) ≤ 2*x*y := by
  rcases le_or_gt B 2 with hb|hb
  · exact h.small hn hx hy hb
  have hy' := hx.trans hy
  have he : excess n x y L B = L/(x+n*y) := by
    unfold excess
    rw [h.alone hb]
    field_simp
  rw [he]
  exact necessary hn hx hy' (h.restricted hn hx hy' hb)

end Block

theorem incompatible {k : ℕ} {x y d L B : ℝ} (ht : 0 < 1+d)
    (hx : 0 < x) (hy : x < y)
    (h : Block ((k:ℝ)+1) x y d L B)
    (s : Slice k x y (1+d) (excess ((k:ℝ)+1) x y L B)) : False :=
  (s.strict ht hx hy).not_ge (h.cap (by positivity) hx hy)

end Subthree.Regular.Tilt
