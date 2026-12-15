import Subthree.HeavyCover

/-! One recurrence controls the heavy mass, with any fixed relation between the positions. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W L A : Type} [Fintype W] [Fintype L] [Fintype A]
  {μ : Weights W} {u : W → L → ℝ} {n k d t : ℕ} {C : ℝ}

theorem Family.large_step (hf : Family μ u n k C) (hd : 2 ≤ d) (hr : room n d C)
    (ht : 2*widthAt n k d^d ≤ n) (R : L → L → Prop) :
    massOf μ u (large μ u n (d+1) R) ≤ lineCost k d C n +
      ↑(d+1) * √(massOf μ u (large μ u n d R) * momentCap k (d+2) C) := by
  apply (massOf_mono (large_subset μ u n d R)).trans
  apply (massOf_union _ _ _ _).trans
  refine add_le_add (hf.minimal_bound hd hr ht) ?_
  apply (massOf_cover _ _ _ _).trans
  simpa only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] using
    sum_le_sum (s := univ) fun i _ => hf.extend_bound (large μ u n d R) i

end Subthree.Labels
