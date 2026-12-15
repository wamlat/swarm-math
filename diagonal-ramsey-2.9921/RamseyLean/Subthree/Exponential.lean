import Subthree.Gibbs

/-! Both signs and absolute values. All constants are independent of
the number of vertices, the size of the support, and the power. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset
variable {V W : Type} [Fintype V] [Fintype W] {μ : Weights W} {ν : Weights V}
  {L : W → V → ℝ} {u δ c : ℝ}

lemma pair (ν : Weights V) (f : V → ℝ) {b d t : ℝ} (hd : t ≤ d)
    (hp : ν.mean (fun i => exp (d*f i)) ≤ b)
    (hm : ν.mean (fun i => exp (d*(-f i))) ≤ b) :
    ν.mean (fun i => exp (t*|f i|)) ≤ 2*b := by
  have hh (i) : exp (t*|f i|) ≤ exp (d*f i) + exp (d*(-f i)) := by
    apply (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hd (abs_nonneg (f i)))).trans
    rcases le_total 0 (f i) with hi|hi
    · rw [abs_of_nonneg hi];exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos hi];exact le_add_of_nonneg_left (exp_pos _).le
  apply (ν.mean_mono hh).trans
  rw [Weights.mean_add]
  linarith only [hp,hm]

def rate (u δ c : ℝ) := min (c/4) (1/K u δ c)

namespace Restricted
variable (h : Restricted μ ν L u δ c)
include h

theorem positive : 0 < rate u δ c := by
  have hp := h.param
  have hk := h.cost
  unfold rate; positivity

theorem row_exp {g : V → ℝ} (hg : ∀ i, |g i| ≤ 1) :
    μ.mean (fun i => exp (rate u δ c * |action ν L g i|)) ≤ 2*(3*exp (2*C u δ)) := by
  apply pair μ _ (min_le_left _ _) (h.forward hg)
  have he := h.forward (g := fun i => -g i) (by intro i; simpa using hg i)
  simpa only [action,mul_neg,Weights.mean,Finset.sum_neg_distrib] using he

theorem col_exp {g : W → ℝ} (hg : ∀ i, |g i| ≤ 1) :
    ν.mean (fun i => exp (rate u δ c * |adjoint μ L g i|)) ≤ 2*exp 1 := by
  apply pair ν _ (min_le_right _ _) (h.reverse hg)
  have he := h.reverse (g := fun i => -g i) (by intro i; simpa using hg i)
  simpa only [adjoint,mul_neg,Weights.mean,Finset.sum_neg_distrib] using he

theorem product {σ : Weights W} {ρ : Weights V} (hs : AC σ μ) (hr : AC ρ ν) :
    σ.mean (fun i => ρ.mean (L i)) ≤
      ((2+C u δ)/(c/2)) * (1+KL σ μ+KL ρ ν) := by
  have he := h.entropy hs hr
  have hp := h.param
  unfold B at he
  rw [div_mul_eq_mul_div,le_div_iff₀' (by positivity : 0 < c/2)]
  linarith only [he,nonneg hs,nonneg hr,mul_nonneg h.const.le (nonneg hs)]

end Restricted
end Subthree.Ent

