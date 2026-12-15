import Subthree.ProductEntropy

/-! An affine version of the entropy test. The parameter may be chosen
after averaging over any auxiliary probability space. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
variable {W V Z I : Type} [Fintype W] [Fintype V] [Fintype Z] [Fintype I]
  {μ : Weights W} {ν : Weights V} {γ : Weights Z} {L : W → V → ℝ}
  {f : W → ℝ} {g : V → ℝ} {b : ℝ}

lemma xlog_line {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    x - xlog x ≤ exp t - t*x := by
  rcases hx.eq_or_lt with he|hp
  · simpa [← he,xlog_zero] using (exp_pos t).le
  have h := Real.log_le_sub_one_of_pos (div_pos (exp_pos t) hp)
  rw [Real.log_div (exp_pos _).ne' hp.ne',Real.log_exp] at h
  have hh := mul_le_mul_of_nonneg_right h hp.le
  rw [sub_mul,sub_mul,div_mul_cancel₀ _ hp.ne'] at hh
  unfold xlog
  linarith only [hh]

lemma xlog_parabola {x : ℝ} (hx : 0 ≤ x) (t : ℝ) :
    xlog x ≤ t*x + exp (-t)*x^2 := by
  rcases hx.eq_or_lt with he|hp
  · simp [← he,xlog_zero]
  have h := Real.log_le_sub_one_of_pos (mul_pos (exp_pos (-t)) hp)
  rw [Real.log_mul (exp_pos _).ne' hp.ne',Real.log_exp] at h
  unfold xlog
  linarith only [mul_le_mul_of_nonneg_left h hp.le,hp]

lemma xlog_second {t : ℝ} (hf : ∀ i, 0 ≤ f i) (ht : 0 ≤ t)
    (ha : μ.mean f ≤ 1) (hq : μ.mean (fun i => f i ^ 2) ≤ exp t) :
    μ.mean (fun i => xlog (f i)) ≤ t + 1 := by
  apply (μ.mean_mono (fun i => xlog_parabola (hf i) t)).trans
  rw [Weights.mean_add,Weights.mean_scale,Weights.mean_scale]
  exact add_le_add ((mul_le_mul_of_nonneg_left ha ht).trans_eq (mul_one _))
    ((mul_le_mul_of_nonneg_left hq (exp_pos _).le).trans_eq (by rw [← exp_add,neg_add_cancel,exp_zero]))

lemma ProductBound.line (h : ProductBound μ ν L b) (hf : ∀ i, 0 ≤ f i)
    (hg : ∀ y, 0 ≤ g y) (t : ℝ) :
    μ.mean (fun i => ν.mean (fun y => L i y * (f i * g y))) ≤
      b * (exp t + μ.mean (fun i => ν.mean (fun y => xlog (f i * g y))) -
        t * μ.mean (fun i => ν.mean (fun y => f i * g y))) := by
  refine (h.raw hf hg).trans (mul_le_mul_of_nonneg_left ?_ h.pos.le)
  simp only [Weights.mean_scale,Weights.mean_right]
  linarith only [xlog_line (mul_nonneg (μ.mean_nonneg hf) (ν.mean_nonneg hg)) t]

end Subthree.Ent
