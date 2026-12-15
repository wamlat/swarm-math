import Subthree.SineClass

/-! The penalties exp(-j) sum to at most two. Taking the class
number to be the integer part of the squared length costs at most
the mean squared length. -/
noncomputable section
namespace Subthree.Signs
open Overlaps Real Finset Ent Coins Filter
open scoped Topology
variable {I W V : Type} [Fintype I] [DecidableEq I] [Fintype W] [Fintype V]
  {μ σ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b c : ℝ}
  {a v : I → ℝ} {m : ℕ}

lemma charges (s : Finset ℕ) : ∑ j ∈ s, exp (-(j:ℝ)) ≤ 2 := by
  have h0 : 0 ≤ (1:ℝ)/2 := by norm_num
  have h1 : (1:ℝ)/2 < 1 := by norm_num
  have he : exp (-1) ≤ 1/2 := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [Real.exp_one_gt_d9])
  have hp (j : ℕ) : exp (-(j:ℝ)) ≤ (1/2:ℝ)^j := by
    rw [← mul_neg_one (j:ℝ),exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le he _
  apply (sum_le_sum (s := s) (fun j _ => hp j)).trans
  apply ((summable_geometric_of_lt_one h0 h1).sum_le_tsum s
    (fun _ _ => by positivity)).trans_eq
  rw [tsum_geometric_of_lt_one h0 h1]
  norm_num

lemma classes (ν : Weights V) (j : V → ℕ) (f : V → ℝ) :
    ∑ k ∈ univ.image j, ν.mean (fun y => if j y = k then f y else 0) = ν.mean f := by
  rw [← Labels.mean_fin ν (univ.image j) (fun y k => if j y = k then f y else 0)]
  simp

lemma sum_classes {f g : V → ℝ} (hb : 0 ≤ b) (j : V → ℕ)
    (hk : ∀ k : ℕ, ν.mean (fun y => if j y = k then f y else 0) ≤
      b*(exp (-(k:ℝ)) + ν.mean (fun y => if j y = k then g y else 0))) :
    ν.mean f ≤ b*(2+ν.mean g) := by
  have he := sum_le_sum (s := univ.image j) (fun k _ => hk k)
  rw [classes,← mul_sum,sum_add_distrib,classes] at he
  exact he.trans (mul_le_mul_of_nonneg_left (add_le_add (charges _) le_rfl) hb)

end Subthree.Signs
