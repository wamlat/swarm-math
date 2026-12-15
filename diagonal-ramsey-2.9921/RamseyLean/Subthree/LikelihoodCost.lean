import Subthree.Likelihood

/-! Entropy of a likelihood ratio perturbed by a factor in [0,2].
The row test has mean one and a controlled second moment. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
variable {W V Z I : Type} [Fintype W] [Fintype V] [Fintype Z] [Fintype I]
  {μ : Weights W} {ν : Weights V} {γ : Weights Z} {L : W → V → ℝ}
  {f : W → ℝ} {g : V → ℝ} {b : ℝ}
variable {σ : Weights W} {u v : Z → ℝ} {r t c : ℝ}

lemma bounded_test_mean (hu : ∀ z, 0 ≤ u z) (hm : γ.mean u = 1) (hv : ∀ z, v z ≤ 2) :
    γ.mean (fun z => u z*v z) ≤ 2 := by
  apply (γ.mean_mono (fun z => mul_le_mul_of_nonneg_left (hv z) (hu z))).trans_eq
  rw [Weights.mean_right,hm,one_mul]

lemma test_xlog (hu : ∀ z, 0 ≤ u z) (hm : γ.mean u = 1) (ht : 0 ≤ t)
    (hq : γ.mean (fun z => u z ^ 2) ≤ exp t) (h0 : ∀ z, 0 ≤ v z) (h1 : ∀ z, v z ≤ 2) :
    γ.mean (fun z => xlog (u z * v z)) ≤ 2*t+4 := by
  have hs (z : Z) : (u z * v z)^2 ≤ u z ^ 2 * 4 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (h0 z) (h1 z) 2).trans_eq (by norm_num))
      (sq_nonneg _)
  have hq' := γ.mean_mono hs
  rw [Weights.mean_right] at hq'
  have he : exp (-t)*(exp t*4) = 4 := by rw [← mul_assoc,← exp_add,neg_add_cancel,exp_zero,one_mul]
  apply (γ.mean_mono (fun z => xlog_parabola (mul_nonneg (hu z) (h0 z)) t)).trans
  rw [Weights.mean_add,Weights.mean_scale,Weights.mean_scale]
  apply add_le_add
  · exact (mul_le_mul_of_nonneg_left (bounded_test_mean hu hm h1) ht).trans_eq (mul_comm _ _)
  exact (mul_le_mul_of_nonneg_left (hq'.trans
    (mul_le_mul_of_nonneg_right hq (by norm_num))) (exp_pos _).le).trans_eq he

lemma likelihood_test (hu : ∀ z, 0 ≤ u z) (hm : γ.mean u = 1) (ht : 0 ≤ t)
    (hq : γ.mean (fun z => u z ^ 2) ≤ exp t) (h0 : ∀ z, 0 ≤ v z) (h1 : ∀ z, v z ≤ 2)
    (hr : 0 ≤ r) (hc : 0 ≤ c) :
    γ.mean (fun z => xlog (r*u z*v z)) + c*γ.mean (fun z => r*u z*v z) ≤
      2*xlog r + 2 + r*(2*t+4+2*c) := by
  have hx : 0 ≤ xlog r + 1 := by
    have h := xlog_line hr 0
    rw [exp_zero] at h
    linarith
  have ha := bounded_test_mean hu hm h1
  have hb := γ.mean_nonneg fun z => mul_nonneg (hu z) (h0 z)
  simp only [mul_assoc r,xlog_mul r,Weights.mean_add,Weights.mean_scale]
  linarith only [mul_le_mul_of_nonneg_left ha hx,hb,
    mul_le_mul_of_nonneg_left (test_xlog hu hm ht hq h0 h1) hr,
    mul_le_mul_of_nonneg_left ha (mul_nonneg hc hr)]

end Subthree.Ent
