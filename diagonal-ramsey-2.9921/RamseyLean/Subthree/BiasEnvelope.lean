import Subthree.BiasWeight

/-! Two elementary upper bounds control the normalized first moment and compare consecutive higher moments. -/
noncomputable section
namespace Subthree.Frob.Loeb.Bias
open Real Filter Finset MeasureTheory ProbabilityTheory
open scoped Topology ENNReal Classical
variable {f g : ℝ → ℝ} {a b c : ℝ}
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω} {N Z X Y : Ω → ℝ}
  {r n m : ℕ} {v t u : ℝ}

lemma weighted_linear {u w : ℝ} (hu : 0 < u) (hw : 0 ≤ w) (x A : ℝ) :
    x*w ≤ A*w + u⁻¹*(exp ((2*u)*x) + exp (-2*u*A)*w^2) := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u*(x-A))) hw
  rw [mul_sub,exp_sub,div_eq_mul_inv,← exp_neg] at h
  rw [← sub_le_iff_le_add',le_inv_mul_iff₀ hu,
    show 2*u*x = u*x+u*x by ring,show -2*u*A = -(u*A) + -(u*A) by ring,
    exp_add,exp_add]
  have ht := sq_nonneg (exp (u*x) - exp (-(u*A))*w)
  nlinarith [mul_nonneg (exp_pos (u*x)).le (mul_nonneg (exp_pos (-(u*A))).le hw)]

lemma weighted_power {x δ : ℝ} (hx : 0 ≤ x) (hd : 0 < δ) (r : ℕ) :
    x^r ≤ (δ⁻¹)^r + δ*x^(r+1) := by
  rcases le_total x δ⁻¹ with h|h
  · exact (pow_le_pow_left₀ hx h _).trans (le_add_of_nonneg_right (by positivity))
  have he : 1 ≤ δ*x := by
    simpa only [mul_inv_cancel₀ hd.ne'] using mul_le_mul_of_nonneg_left h hd.le
  have ht := mul_le_mul_of_nonneg_right he (pow_nonneg hx r)
  rw [one_mul, mul_assoc,← pow_succ'] at ht
  exact ht.trans (le_add_of_nonneg_left (by positivity))

end Subthree.Frob.Loeb.Bias
