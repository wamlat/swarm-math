import Subthree.FeeSeries

/-! A second-order sign condition on a Laplace transform gives
at most two negative roots. If both occur, the derivative at the
first is strictly negative. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory Filter Finset Numeric

open Set

structure Transform where
  L : ℝ → ℝ
  D : ℝ → ℝ
  E : ℝ → ℝ
  a : ℝ
  b : ℝ
  first : ∀ x : ℝ, x < 0 → HasDerivAt L (D x) x
  second : ∀ x : ℝ, x < 0 → HasDerivAt D (E x) x
  strict : ∀ x : ℝ, x < 0 → 0 < E x - (a+b)*D x + a*b*L x

namespace Transform
variable (q : Transform) {x y z : ℝ}

def diff (x : ℝ) := q.D x - q.a * q.L x
def rise (x : ℝ) := exp (-q.b*x) * q.diff x
def aux (x : ℝ) := exp (-q.a*x) * q.L x

lemma aux_diff (hx : x < 0) :
    HasDerivAt q.aux (exp (-q.a*x)*q.diff x) x := by
  convert (((hasDerivAt_id' x).const_mul (-q.a)).exp.fun_mul (q.first x hx)) using 1
  · rfl
  · unfold diff
    ring

lemma rise_diff (hx : x < 0) :
    HasDerivAt q.rise
      (exp (-q.b*x)*(q.E x-(q.a+q.b)*q.D x+q.a*q.b*q.L x)) x := by
  have hd := (q.second x hx).fun_sub ((q.first x hx).const_mul q.a)
  convert ((hasDerivAt_id' x).const_mul (-q.b)).exp.fun_mul hd using 1
  · rfl
  · ring

theorem increasing : StrictMonoOn q.rise (Iio 0) := by
  apply strictMonoOn_of_deriv_pos (convex_Iio _)
  · exact fun x hx => (q.rise_diff hx).continuousAt.continuousWithinAt
  · rw [interior_Iio]
    intro x hx
    rw [(q.rise_diff hx).deriv]
    exact mul_pos (exp_pos _) (q.strict x hx)

lemma middle (h : x < y) (hy : y < 0) (hx₀ : q.L x = 0) (hy₀ : q.L y = 0) :
    ∃ u ∈ Ioo x y, q.rise u = 0 := by
  obtain ⟨u,hu,hd⟩ := exists_hasDerivAt_eq_slope q.aux
    (fun t => exp (-q.a*t)*q.diff t) h
    (fun _ ht => (q.aux_diff (ht.2.trans_lt hy)).continuousAt.continuousWithinAt)
    (fun _ ht => q.aux_diff (ht.2.trans hy))
  simp only [aux,hx₀,hy₀,mul_zero,sub_zero,zero_div,mul_eq_zero,
    (exp_pos _).ne',false_or] at hd
  exact ⟨u,hu,by unfold rise; rw [hd,mul_zero]⟩

theorem first_negative (h : x < y) (hy : y < 0) (hx₀ : q.L x = 0) (hy₀ : q.L y = 0) :
    q.D x < 0 := by
  obtain ⟨u,hu,he⟩ := q.middle h hy hx₀ hy₀
  have hl := (q.increasing (h.trans hy) (hu.2.trans hy) hu.1).trans_eq he
  simp only [rise,diff,hx₀,mul_zero,sub_zero] at hl
  exact neg_of_mul_neg_right hl (exp_pos _).le

theorem at_most_two (h : x < y) (h' : y < z) (hz : z < 0)
    (hx₀ : q.L x = 0) (hy₀ : q.L y = 0) (hz₀ : q.L z = 0) : False := by
  have hy := h'.trans hz
  obtain ⟨u,hu,he⟩ := q.middle h hy hx₀ hy₀
  obtain ⟨v,hv,hf⟩ := q.middle h' hz hy₀ hz₀
  exact (q.increasing (hu.2.trans hy) (hv.2.trans hz)
    (hu.2.trans hv.1)).ne (he.trans hf.symm)

end Transform
end Subthree.Regular
