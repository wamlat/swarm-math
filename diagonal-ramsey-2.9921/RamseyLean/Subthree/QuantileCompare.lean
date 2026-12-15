import Subthree.GammaLaw
import Subthree.NormalQuantile

/-! Direct comparison with the normal density at its quantile. At
either extreme of the difference, the two first derivatives agree.
The equations then bound the error by a times the maximum of |φ z|. -/
noncomputable section
namespace Subthree.Regular
open MeasureTheory Real Set Filter
open scoped Topology

namespace Bell

def center (b : Bell) : Curve where
  g := b.ϕ
  v p := -b.z p
  acc p := -(1/b.ϕ p)
  cont := b.c0
  left := b.left
  right := b.right
  first := b.de
  second p hp := (b.dz p hp).neg

variable (b : Bell) {a : ℝ} (q : GammaData a)

lemma balance {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    (he : q.curve.v x = b.center.v x) :
    (q.curve.acc x - b.center.acc x)*(q.curve.g x * b.ϕ x) =
      q.curve.g x - b.ϕ x - a*(b.ϕ x * b.z x) := by
  have hr := (q.equation x hx).2
  rw [Curve.residual,he] at hr
  change q.curve.g x * q.curve.acc x - a * (-b.z x) + 1 = 0 at hr
  change (q.curve.acc x - -(1/b.ϕ x)) * _ = _
  rw [sub_neg_eq_add,add_mul,← mul_assoc,one_div,
    show (b.ϕ x)⁻¹ * (q.curve.g x * b.ϕ x) = q.curve.g x by
      have := b.pos x hx; field_simp]
  linarith only [congrArg (· * b.ϕ x) hr]

lemma upper_error {K : ℝ} (hk : 0 ≤ K)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |b.ϕ x * b.z x| ≤ K) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    q.curve.g p - b.ϕ p ≤ a*K := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨p,hp⟩ (q.curve.cont.sub b.center.cont)
  refine (hm hp).trans ?_
  rcases hx.1.eq_or_lt with e|h
  · subst x
    rw [Pi.sub_apply,q.curve.left,b.center.left,sub_self]
    exact mul_nonneg q.pos.le hk
  rcases hx.2.eq_or_lt with e|h'
  · subst x
    rw [Pi.sub_apply,q.curve.right,b.center.right,sub_self]
    exact mul_nonneg q.pos.le hk
  have hi : x ∈ Ioo (0:ℝ) 1 := ⟨h,h'⟩
  obtain ⟨he,ha⟩ := Curve.peak hi hm
  have hg : 0 < q.curve.g x := div_pos (q.flux _ (q.support _ hi)) q.pos
  have hd := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ha) (mul_pos hg (b.pos _ hi)).le
  rw [b.balance q hi he] at hd
  exact (sub_nonpos.mp hd).trans (mul_le_mul_of_nonneg_left (abs_le.mp (hb x hx)).2 q.pos.le)

lemma lower_error {K : ℝ} (hk : 0 ≤ K)
    (hb : ∀ x ∈ Icc (0:ℝ) 1, |b.ϕ x * b.z x| ≤ K) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1) :
    b.ϕ p - q.curve.g p ≤ a*K := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn ⟨p,hp⟩ (b.center.cont.sub q.curve.cont)
  refine (hm hp).trans ?_
  rcases hx.1.eq_or_lt with e|h
  · subst x
    rw [Pi.sub_apply,q.curve.left,b.center.left,sub_self]
    exact mul_nonneg q.pos.le hk
  rcases hx.2.eq_or_lt with e|h'
  · subst x
    rw [Pi.sub_apply,q.curve.right,b.center.right,sub_self]
    exact mul_nonneg q.pos.le hk
  have hi : x ∈ Ioo (0:ℝ) 1 := ⟨h,h'⟩
  obtain ⟨he,ha⟩ := Curve.peak hi hm
  have hg : 0 < q.curve.g x := div_pos (q.flux _ (q.support _ hi)) q.pos
  have hd := mul_nonneg (sub_nonneg.mpr ha) (mul_pos hg (b.pos _ hi)).le
  rw [b.balance q hi he.symm] at hd
  change b.ϕ x - q.curve.g x ≤ _
  linarith only [hd,mul_le_mul_of_nonneg_left (abs_le.mp (hb x hx)).1 q.pos.le]

theorem uniform : ∃ K : ℝ, 0 ≤ K ∧ ∀ {a : ℝ} (q : GammaData a),
    ∀ p ∈ Icc (0:ℝ) 1, |q.curve.g p - b.ϕ p| ≤ a*K := by
  obtain ⟨x,hx,hm⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr zero_le_one) b.c1.abs
  exact ⟨|b.ϕ x * b.z x|,abs_nonneg _,fun q p hp => abs_sub_le_iff.mpr
    ⟨b.upper_error q (abs_nonneg _) (fun _ hu => hm hu) hp,
     b.lower_error q (abs_nonneg _) (fun _ hu => hm hu) hp⟩⟩

end Bell
end Subthree.Regular
