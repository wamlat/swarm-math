import Subthree.WickPartialProduct

/-! The Wick polynomial is the sum of all partial pairing weights. Renaming slots preserves the weight. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor Wick
open scoped Classical Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
namespace Chaos
variable {A B D K I J S T : Type} [Fintype A] [Fintype B] [Fintype D] [Fintype K]
  [Fintype I] [Fintype J] [Fintype S] [Fintype T] [DecidableEq A] [DecidableEq B]
  [DecidableEq D] [DecidableEq K] [DecidableEq I] [DecidableEq J]
  {c d : A → A → ℝ}
variable {x : A → ℝ} {y : B → ℝ} {v : B → B → ℝ}

theorem shifted_sum (hc : ∀ i j, c i j = c j i) :
    shifted x c = ∑ f : PartialMatching A, partialWeight x c f := by
  rw [← (partialEquiv A).sum_comp,Fintype.sum_sigma]
  unfold shifted
  apply sum_congr rfl
  intro t _
  rw [piece,paired,mul_sum]
  apply sum_congr rfl
  intro m _
  exact (partial_product slotNumber slot_inj hc t m).symm

lemma partial_congr (e : A ≃ B) (hv : ∀ i j, v i j = v j i)
    (hx : ∀ i, x i = y (e i)) (hc : ∀ i j, c i j = v (e i) (e j))
    {f : PartialMatching A} {g : PartialMatching B} (h : ∀ i, e (f.val i) = g.val (e i)) :
    partialWeight x c f = partialWeight y v g := by
  have hs (i j) : c i j = c j i := by rw [hc,hc,hv]
  rw [← partial_orientation _ (slot_inj.comp e.injective) hs,partialWeight,← e.prod_comp]
  apply prod_congr rfl
  intro i _
  simp only [factorAt,Function.comp_apply,← h,e.injective.eq_iff,hx,hc]

end Chaos

end Subthree.Frob.Residual.Retain
