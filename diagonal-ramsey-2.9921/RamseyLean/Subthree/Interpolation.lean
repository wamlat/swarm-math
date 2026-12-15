import Subthree.Profile

/-! The last step in the change-of-intensity comparison (§§5 and 54).
In the small-mass case, integrate the segment coordinate first. This
avoids an auxiliary probability measure and a limiting Jensen argument. -/
noncomputable section
namespace Subthree.Compare
open Real Overlaps.Bounds

lemma chord {P Q S a b c d x y v : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (hx : x ≤ mix a b v) (hy : y ≤ mix c d v)
    (h₀ : P*exp a + Q*exp c ≤ S) (h₁ : P*exp b + Q*exp d ≤ S) :
    P*exp x + Q*exp y ≤ S := by
  have le {z j k : ℝ} (h : z ≤ mix j k v) : exp z ≤ mix (exp j) (exp k) v :=
    (exp_le_exp.mpr h).trans (convexOn_exp.2 (Set.mem_univ j) (Set.mem_univ k)
      (sub_nonneg.mpr hv') hv (by ring))
  have h₁' := mul_le_mul_of_nonneg_left (le hx) hp
  have h₂' := mul_le_mul_of_nonneg_left (le hy) hq
  unfold mix at h₁' h₂'
  linarith only [h₁',h₂',mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr hv'),
    mul_le_mul_of_nonneg_left h₁ hv]

lemma ray {P Q S x y u m : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hu : 0 ≤ u) (hu' : u ≤ m) (h₀ : P+Q ≤ S) (h₁ : P*exp (m*x)+Q*exp (m*y) ≤ S) :
    P*exp (u*x)+Q*exp (u*y) ≤ S := by
  rcases (hu.trans hu').eq_or_lt with e|hm
  · have hz : u = 0 := by linarith
    simpa [hz] using h₀
  have he (x : ℝ) : u*x ≤ mix 0 (m*x) (u/m) := by
    unfold mix
    apply le_of_eq
    field_simp
    ring
  exact chord hp hq (div_nonneg hu hm.le) ((div_le_one hm).mpr hu') (he x) (he y)
    (by simpa using h₀) h₁

lemma large {P Q S a b m : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hm : 0 < m) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : m ≤ a+b)
    (h₁ : P*exp (-m)+Q ≤ S) (h₂ : P+Q*exp (-m) ≤ S) :
    P*exp (-a)+Q*exp (-b) ≤ S := by
  let u := min a m
  have h : 0 ≤ u := le_min ha hm.le
  refine chord hp hq (div_nonneg h hm.le) ((div_le_one hm).mpr (min_le_right a m))
    (a := 0) (b := -m) (c := -m) (d := 0) ?_ ?_ (by simpa using h₂) (by simpa using h₁)
  · rw [show mix 0 (-m) (u/m) = -u by unfold mix; field_simp; ring]
    exact neg_le_neg (min_le_left _ _)
  · rw [show mix (-m) 0 (u/m) = u - m by unfold mix; field_simp; ring]
    exact le_sub_iff_add_le.mpr (le_min (by linarith) (by linarith))

lemma small {P Q S p q u M m : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hu : 0 ≤ u) (hu' : u ≤ M) (hM : M ≤ m) (h₀ : P+Q ≤ S)
    (h₁ : P*exp (m*p) + Q*exp (-m) ≤ S) (h₂ : P*exp (-m) + Q*exp (m*q) ≤ S) :
    P*exp (u*p-(M-u)) + Q*exp ((M-u)*q-u) ≤ S := by
  rcases (hu.trans hu').eq_or_lt with he|hm
  · have h : u = 0 := by linarith
    simpa [h,← he] using h₀
  have hl := ray (x := -1) (y := q) hp hq hm.le hM h₀ (by simpa using h₂)
  have hr := ray (x := p) (y := -1) hp hq hm.le hM h₀ (by simpa using h₁)
  refine chord hp hq (div_nonneg hu hm.le) ((div_le_one hm).mpr hu') ?_ ?_ hl hr
  · apply le_of_eq; unfold mix; field_simp; ring
  · apply le_of_eq; unfold mix; field_simp; ring

/-- The one-column record uses the same convexity argument on one ray. -/
theorem solo {P Q m p Δ u : ℝ} (hp : 0 ≤ P) (hq : 0 ≤ Q)
    (hu : 0 ≤ u)
    (test : P*exp (-m)+Q*max (exp Δ) (exp (m*p)) ≤ P+Q) :
    P*exp (-u)+Q*(if m ≤ u then exp Δ else exp (u*p)) ≤ P+Q := by
  split
  · rename_i h
    exact (add_le_add (mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg h)) hp)
      (mul_le_mul_of_nonneg_left (le_max_left _ _) hq)).trans test
  · rename_i h
    have hl := (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (le_max_right _ _) hq)).trans test
    simpa using ray (x := -1) (y := p) hp hq hu (not_le.mp h).le le_rfl (by simpa using hl)

end Subthree.Compare
