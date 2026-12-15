import Subthree.ProjectionEstimate

/-! The cost of a tilted row mean follows from the original exponential
test at the constant column. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b c : ℝ}
  {a v : I → ℝ} {m : ℕ}
variable {A : W → I → ℝ} {D : V → I → ℝ}
variable {s K : ℝ}

open Weighted
variable {α H M : ℝ}

lemma Tests_negative (h : Tests μ ν L α H) (ha : 0 < α)
    (hh : 0 ≤ H) (hs : AC σ μ) :
    -σ.mean (fun i => ν.mean (L i)) ≤ (1+H)/α*(1+KL σ μ) := by
  have hm : μ.mean (fun i => exp (α*|ν.mean (L i)|)) ≤ H := by
    simpa only [action,mul_one] using h (fun _ => 1) (by simp)
  have he := gibbs hs (fun i => α*|ν.mean (L i)|)
  rw [Weights.mean_scale] at he
  have hi : -σ.mean (fun i => ν.mean (L i)) ≤ σ.mean (fun i => |ν.mean (L i)|) := by
    have hh := σ.mean_mono (fun i => neg_le_abs (ν.mean (L i)))
    simpa only [Weights.mean,mul_neg,sum_neg_distrib] using hh
  apply hi.trans
  rw [div_mul_eq_mul_div,le_div_iff₀' ha]
  linarith only [he,hm,mul_nonneg hh (Ent.nonneg hs)]

def budget (b M α H : ℝ) := b + M + (1+H)/α

theorem of_tests (h : ProductBound μ ν L b) (hm : 0 ≤ M) (hs : 0 ≤ s)
    (hl : ∀ i y, |L i y| ≤ M*s) (ht : Tests μ ν L α H) (ha : 0 < α) (hh : 0 ≤ H) :
    Bounds μ ν L s b (budget b M α H) := by
  have hb := h.pos
  have hx : 0 < (1+H)/α := by positivity
  refine ⟨by unfold budget; positivity,h,by unfold budget; linarith,?_,?_⟩
  · exact fun i y => (hl i y).trans
      (mul_le_mul_of_nonneg_right (by unfold budget; linarith) hs)
  intro σ hr
  exact (Tests_negative ht ha hh hr).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity))
      (add_nonneg zero_le_one (Ent.nonneg hr)))

end Subthree.Signs
