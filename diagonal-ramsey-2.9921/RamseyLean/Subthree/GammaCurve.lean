import Subthree.FeeCompare

/-! The comparison equation from a gamma distribution function P and
the flux Q = y P'(y) / ν. Write a = 1/√ν. The inverse is only used on
the open unit interval. Its endpoint values encode zero flux. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set
open scoped Topology

structure GammaData (a : ℝ) where
  pos : 0 < a
  P : ℝ → ℝ
  Q : ℝ → ℝ
  y : ℝ → ℝ
  flux : ∀ t : ℝ, 0 < t → 0 < Q t
  cdf : ∀ t : ℝ, 0 < t → HasDerivAt P (Q t / (a^2*t)) t
  diff : ∀ t : ℝ, 0 < t → HasDerivAt Q ((1 - a^2*t) * (Q t / (a^2*t))) t
  support : ∀ p ∈ Ioo (0:ℝ) 1, 0 < y p
  inverse : ∀ p ∈ Ioo (0:ℝ) 1, P (y p) = p
  continuous : ∀ p ∈ Ioo (0:ℝ) 1, ContinuousAt y p
  cont : ContinuousOn (fun p => Q (y p)) (Icc 0 1)
  left : Q (y 0) = 0
  right : Q (y 1) = 0

namespace GammaData
variable {a : ℝ} (u : GammaData a)

def density (x : ℝ) := u.Q (u.y x) / (a^2*u.y x)

lemma density_pos {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : 0 < u.density x :=
  div_pos (u.flux _ (u.support x hx)) (mul_pos (sq_pos_of_pos u.pos) (u.support x hx))

lemma dy {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1) : HasDerivAt u.y (u.density x)⁻¹ x := by
  refine HasDerivAt.of_local_left_inverse (u.continuous x hx)
    (u.cdf _ (u.support x hx)) (u.density_pos hx).ne' ?_
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with t ht
  exact u.inverse t ht

def curve : Curve where
  g p := u.Q (u.y p) / a
  v p := (1-a^2*u.y p)/a
  acc p := -a * (u.density p)⁻¹
  cont := u.cont.div_const a
  left := by rw [u.left,zero_div]
  right := by rw [u.right,zero_div]
  first := by
    intro x hx
    have dh : HasDerivAt u.Q ((1-a^2*u.y x) * u.density x) (u.y x) :=
      u.diff _ (u.support x hx)
    have h := (dh.comp x (u.dy hx)).div_const a
    rw [mul_assoc,mul_inv_cancel₀ (u.density_pos hx).ne',mul_one] at h
    exact h
  second := by
    intro x hx
    convert (((u.dy hx).const_mul (a^2)).const_sub 1).div_const a using 1
    have ha := u.pos
    field_simp

theorem equation (p : ℝ) (hp : p ∈ Ioo (0:ℝ) 1) :
    u.curve.acc p < 0 ∧ u.curve.residual a p = 0 := by
  have ha := u.pos
  have hy := u.support p hp
  have hq := u.flux _ hy
  constructor
  · exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr ha) (inv_pos.mpr (u.density_pos hp))
  · dsimp only [Curve.residual,curve,density]
    field_simp
    ring

def theta (p : ℝ) := u.Q (u.y p) / p

lemma theta_pos {p : ℝ} (hp : p ∈ Ioo (0:ℝ) 1) : 0 < u.theta p :=
  div_pos (u.flux _ (u.support p hp)) hp.1

end GammaData
end Subthree.Regular
