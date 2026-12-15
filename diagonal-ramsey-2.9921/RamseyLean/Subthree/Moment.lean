import Subthree.Tails

/-! An explicit chi-square bound. The product of the two exponential
moments cancels the linear part in the exponent. -/
noncomputable section
namespace Subthree.Tails
open Overlaps Real Finset
variable {V : Type} [Fintype V] {ζ ν : Weights V} {S : Finset V}
  {u δ a d : ℝ}

lemma even_bound (ha : 0 ≤ a) (hd : 0 < d) (had : 2*a ≤ d) {x : ℝ} (hx : 0 ≤ x) :
    exp (a*x) + exp (-(a*x)) ≤ 2 + 16*(a/d)^2 * exp (d*x) := by
  let t := a*x
  let y := d*x
  have ht : 0 ≤ t := mul_nonneg ha hx
  have hy : 0 ≤ y := mul_nonneg hd.le hx
  have ht' : t ≤ y/2 := by linarith only [mul_le_mul_of_nonneg_right had hx]
  have he : exp t * exp (-t) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
  have h1 : exp t-1 ≤ exp t*t := by
    linarith only [he,mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-t)) (exp_pos t).le]
  have h2 : 1-exp (-t) ≤ t := by linarith only [Real.add_one_le_exp (-t)]
  have h3 := mul_le_mul h1 h2 (by linarith [exp_le_one_iff.mpr (neg_nonpos.mpr ht)])
    (mul_nonneg (exp_pos t).le ht)
  have h4 : exp t + exp (-t) ≤ 2 + t^2*exp t := by linarith only [he,h3]
  have h5 : y^2 ≤ 16*exp (y/2) := by
    have h : y ≤ 4*exp (y/4) := by linarith [Real.add_one_le_exp (y/4)]
    have hh := pow_le_pow_left₀ hy h 2
    rw [mul_pow (4:ℝ),← Real.exp_nat_mul] at hh
    norm_num at hh
    rwa [show y/2 = 2*(y/4) by ring]
  apply h4.trans
  have h6 := mul_le_mul h5 (exp_le_exp.mpr ht') (exp_pos t).le (by positivity)
  rw [mul_assoc,← exp_add,add_halves] at h6
  have e : t = (a/d)*y := by unfold t y;field_simp
  have e' : t^2 = (a/d)^2*y^2 := by rw [e,mul_pow]
  rw [e']
  change _ ≤ 2+16*(a/d)^2*exp y
  linarith only [mul_le_mul_of_nonneg_left h6 (sq_nonneg (a/d))]

lemma moment_product (ha : 0 ≤ a) (hd : 0 < d) (had : 2*a ≤ d)
    (f : V → ℝ) (h₁ : ζ.mean (fun i => exp (d*f i)) ≤ 2)
    (h₂ : ζ.mean (fun i => exp (-d*f i)) ≤ 2) :
    ζ.mean (fun i => exp (a*f i))*ζ.mean (fun i => exp (-a*f i)) ≤ 1+1088*(a/d)^2 := by
  have hp (i : V) : exp (a*f i) + exp (-a*f i) ≤
      2+16*(a/d)^2*(exp (d*f i)+exp (-d*f i)) := by
    rcases le_total 0 (f i) with h|h
    · rw [neg_mul a]
      exact (even_bound ha hd had h).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (exp_pos _).le) (by positivity)) _)
    · have hh := even_bound ha hd had (neg_nonneg.mpr h)
      rw [mul_neg,neg_neg,mul_neg] at hh
      rw [neg_mul a,neg_mul d,add_comm (exp _)]
      exact hh.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (exp_pos _).le) (by positivity)) _)
  have h := ζ.mean_mono hp
  rw [Weights.mean_add,Weights.mean_add,Weights.mean_const,Weights.mean_scale,Weights.mean_add] at h
  let A := ζ.mean (fun i => exp (a*f i))
  let B := ζ.mean (fun i => exp (-a*f i))
  have hu : A+B ≤ 2 + 64*(a/d)^2 := by
    linarith only [h,mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) (sq_nonneg (a/d))]
  have hl : 0 ≤ A+B := add_nonneg (ζ.mean_nonneg (fun _ => (exp_pos _).le))
    (ζ.mean_nonneg (fun _ => (exp_pos _).le))
  have hq := pow_le_one₀ (div_nonneg ha hd.le) ((div_le_one hd).mpr (by linarith)) (n := 2)
  change A*B ≤ _
  linarith only [pow_le_pow_left₀ hl hu 2,sq_nonneg (A-B),
    mul_le_mul_of_nonneg_left hq (sq_nonneg (a/d))]

end Subthree.Tails
