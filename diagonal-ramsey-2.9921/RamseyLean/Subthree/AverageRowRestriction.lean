import Subthree.AverageChooseLaw

/-! The payoff from the selected row set is a lower bound on the full nonnegative product average. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

open ES
variable [DecidableEq W] [DecidableEq V] {A : Finset V} {B : Finset W}

omit [DecidableEq W] in
lemma restrict_payoff (hr : Range K M) (ν : Weights V) (A : Finset V)
    (τ : Weights (Fin k → W)) :
    mass ν A * payoff (cutLaw ν A) τ K ≤ payoff ν τ K := by
  rw [payoff,payoff,← Weights.mean_scale]
  apply τ.mean_mono
  intro v
  rw [← cut_test,Weights.mean]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ =>
    mul_nonneg (ν.nonneg i) (prod_nonneg fun l _ => (hr i (v l)).1)

lemma combine {x y z u e l f : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hu : a ≤ u)
    (hp : 0 < a) (hz : x*y ≤ z) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hl : l ≤ x) (h : u*f ≤ u*y + e) : l*f ≤ z + e/a := by
  have ht : 0 < u := hp.trans_le hu
  have h₁ : f ≤ y+e/a := by
    apply sub_le_iff_le_add'.mp
    apply le_trans _ (div_le_div_of_nonneg_left he hp hu)
    rw [le_div_iff₀' ht]
    linarith only [h]
  apply (mul_le_mul hl h₁ hf hx.1).trans
  rw [mul_add]
  exact add_le_add hz (mul_le_of_le_one_left (div_nonneg he hp.le) hx.2)

end Averaging

end Subthree
