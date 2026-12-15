import Subthree.RestrictHessian
import Subthree.LaplaceSign

/-! The necessary conditions used from a fixed-dimensional positive
maximum. Establishing these identities for the maximizing Gaussian
quadratic form is a separate step. -/
noncomputable section
namespace Subthree.Regular
open Real Finset

variable {m : ℕ} {w : Fin m → ℝ}

def root (x : ℝ) := -(1/(2*x))

lemma root_lt {x y : ℝ} (h : 0 < x) (hl : x < y) : root x < root y :=
  neg_lt_neg (one_div_lt_one_div_of_lt (by positivity)
    (mul_lt_mul_of_pos_left hl (by norm_num)))

structure Critical (w : Fin m → ℝ) where
  positive : ∀ i, 0 < w i
  d : ℝ
  z : ℝ
  hz : 0 < z
  level : z = (1+d) * ∑ i, w i
  C : ℝ
  hC : 0 < C
  curvature : Curvature w d
  signed : ℝ → ℝ
  shape : Valley signed
  stationary : ∀ i, laplace signed 0 (root (w i)) = 0
  repeated : ∀ i j, i ≠ j → w i = w j →
    curvature.D i i + curvature.D j j - curvature.D i j - curvature.D j i =
      -(4 * (root (w i))^2 / C) * laplace signed 1 (root (w i))
  angular : ∀ (k : ℕ), m = k+2 → ∀ i y, w i < y → (∀ j, j ≠ i → w j = y) →
    Tilt.mean (Tilt.Angular.law k) (z*(1/w i-1/y)/2) = w i / (w i+((k:ℝ)+1)*y)

namespace Critical
variable (c : Critical w) {i j l : Fin m}
include c

lemma negative (i : Fin m) : root (w i) < 0 :=
  neg_lt_zero.mpr (one_div_pos.mpr (mul_pos (by norm_num) (c.positive i)))

lemma triple (h : w i < w j) (h' : w j < w l) : False :=
  c.shape.transform.at_most_two (root_lt (c.positive i) h)
    (root_lt (c.positive j) h') (c.negative l)
    (c.stationary i) (c.stationary j) (c.stationary l)

lemma once (h : w i < w j) (hl : l ≠ i) : w l ≠ w i := by
  intro he
  have hd : laplace c.signed 1 (root (w i)) < 0 :=
    c.shape.transform.first_negative (root_lt (c.positive i) h)
      (c.negative j) (c.stationary i) (c.stationary j)
  have hs := c.curvature.pair i l
  rw [c.repeated i l hl.symm he.symm] at hs
  have hp : 0 < 4*(root (w i))^2 / c.C :=
    div_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (c.negative i).ne)) c.hC
  exact hs.not_gt (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hp) hd)

lemma other (h : w i < w j) (l : Fin m) (hl : l ≠ i) : w l = w j := by
  have he : w i < w l := lt_of_not_ge (fun hh =>
    (c.once h hl) (hh.eq_or_lt.resolve_right (fun h' => c.triple h' h)))
  exact le_antisymm (le_of_not_gt (c.triple h)) (le_of_not_gt (c.triple he))

lemma impossible (h : w i < w j) : False := by
  have hij : i ≠ j := fun e => h.ne (congrArg w e)
  have hn : 2 ≤ m := by omega
  obtain ⟨k,hk⟩ : ∃ k, m = k+2 := ⟨m-2,by omega⟩
  have he : ((univ.erase i).card:ℝ) = (k:ℝ)+1 := by
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,
      show m-1 = k+1 by omega]
    push_cast
    rfl
  have hs := c.other h
  have hz := c.level.trans (congrArg ((1+c.d)*·) (Curvature.group he hs))
  exact Tilt.no_outlier k (c.positive i) h c.hz hz (c.angular k hk i _ h hs)
    (c.curvature.restrict rfl hs he (by positivity) (c.positive i) h)

theorem equal (i j : Fin m) : w i = w j :=
  le_antisymm (le_of_not_gt c.impossible) (le_of_not_gt c.impossible)

end Critical
end Subthree.Regular
