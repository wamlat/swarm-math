import Subthree.LossPairEntry

/-! Two Frobenius bounds give a vanishing error at fixed approximation quality and threshold. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}

lemma pair_total [DecidableEq I] (hf : Family μ f n k C) (hg : Family μ g n m D)
    (hu : Family ν u n r H) :
    (Wick.squared μ).mean (pairPaid f g (freePair (peak μ f g n) n) (joint ν n u u)) ≤
      |pairLevel n| * (massBound m D + massBound r H) := by
  rw [pairPaid_mean]
  apply (sum_le_sum (s := univ) fun l _ =>
    sum_le_sum (s := univ) fun q _ => pair_entry_cost hf hg hu l q).trans
  simp only [← mul_sum,sum_add_distrib]
  have ht := add_le_add (Mixed.total hg) (Mixed.total hu)
  rw [← mul_add] at ht
  apply le_trans (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ |pairLevel n|/(n:ℝ)^2))
  have hn : 0 < (n:ℝ) := by exact_mod_cast hf.power
  rw [← mul_assoc,div_mul_cancel₀ _ (by positivity)]

end Subthree.Labels
