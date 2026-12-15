import Subthree.LossCollisionBound

/-! Quantitative overlap bound for any approximation admitting a bounded family of large responses. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}

lemma maxShared_mean [DecidableEq I] (hf : Family μ f n k C) (hg : Family μ g n m D)
    (hu : Family ν (highList δ u) n r H) (hd : 0 < δ) (he : (n:ℝ)⁻¹ * ν.mean
      (fun y => ∑ l, (signal μ L g y l - u y l)^2) ≤ η) :
    (Wick.squared μ).mean (maxShared ν f g (highColumns μ L g δ) n
      (freePair (peak μ f g n) n)) ≤
      |pairLevel n| * (massBound m D + massBound r H) + 2 * (C*D*surcharge δ*η) := by
  apply ((Wick.squared μ).mean_mono (maxShared_le hf hg hu hd L _)).trans
  rw [Weights.mean_add,Weights.mean_scale]
  exact add_le_add (pair_total hf hg hu)
    (mul_le_mul_of_nonneg_left (charge_cost hf hg _ _ δ he) (by norm_num))

end Subthree.Labels
