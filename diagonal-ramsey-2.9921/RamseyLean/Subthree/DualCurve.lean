import Subthree.StripMass
import Subthree.Curvature

/-! The dual objective along a quadratic curve of moments
and a straight line in the coefficients. -/
noncomputable section
namespace Subthree.Regular
open Real MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

open _root_.Subthree.Regular.Frame
namespace Box
variable {m n : ℕ} {d t : ℝ}


namespace Path
def move (a b e : ℝ) := a+e*b
def bend (w l q e : ℝ) := w+e*l+e^2*q
def rate (l q e : ℝ) := l+2*e*q

def term (t a b w l q e : ℝ) := offer t (bend w l q e) (move a b e)
def first (t a b w l q e : ℝ) :=
  t^2*(b*bend w l q e + move a b e*rate l q e) - t*b + (t*b)/(1+t*move a b e)
def second (t a b l q : ℝ) := t^2*(2*(b*l+a*q) - (b/(1+t*a))^2)

lemma linear (a b e : ℝ) : HasDerivAt (move a b) b e := by
  convert ((hasDerivAt_id' e).mul_const b).const_add a using 1
  · rfl
  simp

lemma quadratic (w l q e : ℝ) : HasDerivAt (bend w l q) (rate l q e) e := by
  convert (linear w l e).add (((hasDerivAt_id' e).pow 2).mul_const q) using 1
  · rfl
  simp [rate]

lemma deriv (t a b w l q e : ℝ) (h : 0 < 1+t*move a b e) :
    HasDerivAt (term t a b w l q) (first t a b w l q e) e := by
  have ha := linear a b e
  have hw := quadratic w l q e
  have ht := ha.const_mul t
  convert (((ha.const_mul (t^2)).mul hw).sub ht).add ((ht.const_add 1).log h.ne') using 1
  · rfl
  unfold first
  ring

lemma deriv2 (t a b w l q : ℝ) (h : 0 < 1+t*a) :
    HasDerivAt (first t a b w l q) (second t a b l q) 0 := by
  have hr : HasDerivAt (rate l q) (2*q) 0 := by
    convert ((((hasDerivAt_id' (0:ℝ)).const_mul 2).mul_const q).const_add l) using 1
    · rfl
    simp
  have ha := linear a b 0
  have hw := quadratic w l q 0
  have hu : 1+t*move a b 0 ≠ 0 := by simpa [move] using h.ne'
  have hd := (hasDerivAt_const (0:ℝ) (t*b)).div ((ha.const_mul t).const_add 1) hu
  convert ((((hw.const_mul b).add (ha.mul hr)).const_mul (t^2)).sub_const (t*b)).add hd using 1
  · rfl
  simp only [rate,move,second,div_pow,zero_mul,mul_zero,add_zero]
  ring

lemma nearby (a b : Fin m → ℝ) (ha : ∀ i, 0 < a i) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ i, 0 < move (a i) (b i) e := by
  apply eventually_all.mpr
  intro i
  exact (linear (a i) (b i) 0).continuousAt.eventually
    (lt_mem_nhds (by simpa [move] using ha i))

lemma positive (w l q : Fin m → ℝ) (hw : ∀ i, 0 < w i) :
    ∀ᶠ e in 𝓝 (0:ℝ), ∀ i, 0 < bend (w i) (l i) (q i) e := by
  apply eventually_all.mpr
  intro i
  exact (quadratic (w i) (l i) (q i) 0).continuousAt.eventually
    (lt_mem_nhds (by simpa [bend] using hw i))

theorem bound (a b w l q : Fin m → ℝ) (ht : 0 < t) (ha : ∀ i, 0 < a i)
    (hm : ∀ᶠ e in 𝓝 (0:ℝ), dual t (fun i => bend (w i) (l i) (q i) e)
      (fun i => move (a i) (b i) e) ≤ dual t w a) :
    2 * ∑ i, (b i * l i + a i * q i) ≤ ∑ i, (b i/(1+t*a i))^2 := by
  let F := fun i => term t (a i) (b i) (w i) (l i) (q i)
  let G := fun i => first t (a i) (b i) (w i) (l i) (q i)
  have hp (i) : 0 < 1+t*a i := add_pos zero_lt_one (mul_pos ht (ha i))
  have hmax : IsLocalMax (fun e => ∑ i, F i e) 0 := by
    filter_upwards [hm] with e he
    have h := (div_le_div_iff_of_pos_right (show (0:ℝ) < 2 by norm_num)).mp he
    simpa only [F,term,bend,move,zero_pow (by decide : 2 ≠ 0),zero_mul,add_zero] using h
  have hd : ∀ᶠ e in 𝓝 (0:ℝ), HasDerivAt (fun u => ∑ i, F i u) (∑ i, G i e) e := by
    filter_upwards [nearby a b ha] with e he
    exact HasDerivAt.fun_sum (A := F) (fun i _ => deriv _ _ _ _ _ _ e
      (add_pos zero_lt_one (mul_pos ht (he i))))
  have hd' := HasDerivAt.fun_sum (u := Finset.univ) (A := G)
    (A' := fun i => second t (a i) (b i) (l i) (q i))
    (fun i _ => deriv2 _ _ _ _ _ _ (hp i))
  have h := Variation.second_local hd hd' hmax
  simp only [second,← Finset.mul_sum,Finset.sum_sub_distrib] at h
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right h (sq_pos_of_pos ht))

end Path
end Box
end Subthree.Regular
