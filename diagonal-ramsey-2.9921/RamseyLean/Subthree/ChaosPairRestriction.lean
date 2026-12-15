import Subthree.ChaosPairSum

/-! A pairing which respects a partition has the product of the weights of its restrictions. -/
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

omit [Fintype I] [DecidableEq A] in
lemma weight_fibers (t : A → I) (hc : ∀ i j, c i j = c j i) (m : Within t)
    (i : I) :
    weight (fun a b : Fiber t i => c a.val b.val) (onFibers t m i) =
      ∏ a : Fiber t i, oriented slotNumber c m.val a.val := by
  rw [← oriented_product (fun a : Fiber t i => slotNumber a.val)
    ((slot_inj (A := A)).comp Subtype.val_injective)
    (c := fun a b : Fiber t i => c a.val b.val) (fun a b => hc a.val b.val) (onFibers t m i)]
  rfl

omit [DecidableEq A] in
lemma partition_weight (t : A → I) (hc : ∀ i j, c i j = c j i) (m : Within t) :
    weight c m.val =
      ∏ i, weight (fun a b : Fiber t i => c a.val b.val) (onFibers t m i) := by
  simp only [weight_fibers t hc,Fintype.prod_fiberwise,oriented_product slotNumber slot_inj hc]


end Chaos

end Subthree.Frob.Residual.Retain
