import Subthree.SparseBound

/-! A quadratic upper bound for a single product test. We can use the
positive adjoint itself as a test and absorb its second moment. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
variable {W V Z I : Type} [Fintype W] [Fintype V] [Fintype Z] [Fintype I]
  {μ : Weights W} {ν : Weights V} {γ : Weights Z} {L : W → V → ℝ}
  {f : W → ℝ} {g : V → ℝ} {b : ℝ}

lemma ProductBound.quadratic (h : ProductBound μ ν L b)
    (hf : ∀ i, 0 ≤ f i) (ho : ∀ i, f i ≤ 1) (hg : ∀ y, 0 ≤ g y) (r t : ℝ) :
    μ.mean (fun i => ν.mean (fun y => L i y * (f i * g y))) ≤
      b * (exp t + (r-t)*(μ.mean f*ν.mean g) + exp (-r)*ν.mean (fun y => g y ^ 2)) := by
  have hx (i : W) (y : V) : xlog (f i * g y) ≤ r * (f i * g y) + exp (-r)*g y ^ 2 := by
    apply (xlog_parabola (mul_nonneg (hf i) (hg y)) r).trans
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (mul_nonneg (hf i) (hg y))
        (mul_le_of_le_one_left (hg y) (ho i)) _) (exp_pos _).le)
  have hh := μ.mean_mono (fun i => ν.mean_mono (hx i))
  simp only [Weights.mean_add,Weights.mean_scale,Weights.mean_right,Weights.mean_const] at hh
  apply (h.line hf hg t).trans
  apply mul_le_mul_of_nonneg_left _ h.pos.le
  simp only [Weights.mean_scale,Weights.mean_right]
  linarith only [hh]

lemma test_adjoint (μ : Weights W) (ν : Weights V) (L : W → V → ℝ) (f : W → ℝ) (g : V → ℝ) :
    μ.mean (fun i => ν.mean (fun y => L i y * (f i * g y))) =
      ν.mean (fun y => adjoint μ L f y * g y) := by
  rw [μ.mean_comm ν (fun i y => L i y * (f i * g y))]
  simp only [adjoint,← mul_assoc,Weights.mean_right]

lemma ProductBound.absorb (h : ProductBound μ ν L b)
    (hf : ∀ i, 0 ≤ f i) (ho : ∀ i, f i ≤ 1) (hg : ∀ y, 0 ≤ g y)
    {N : ℝ} (hn : 0 < N) :
    ν.mean (fun y => adjoint μ L f y * g y) ≤
      2*b^2/N^2 + 2*b*log N*μ.mean f*ν.mean g + ν.mean (fun y => g y ^ 2)/2 := by
  have hb := h.pos
  rw [← test_adjoint]
  apply (h.quadratic hf ho hg (log (2*b)) (log (2*b) - 2*log N)).trans_eq
  rw [exp_sub,exp_neg,exp_log (by positivity),two_mul (log N),exp_add,exp_log hn]
  field_simp
  ring

end Subthree.Ent
