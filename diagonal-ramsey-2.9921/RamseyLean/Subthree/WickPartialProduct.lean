import Subthree.WickPartialBijection

/-! Compute an involution weight by taking the singletons and one oriented copy of every pair. -/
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

def factorAt (q : A → ℕ) (x : A → ℝ) (c : A → A → ℝ) (f : PartialMatching A) (i : A) :=
  if f.val i = i then x i else if q i < q (f.val i) then c i (f.val i) else 1

def partialWeight (x : A → ℝ) (c : A → A → ℝ) (f : PartialMatching A) :=
  ∏ i, factorAt slotNumber x c f i

lemma partial_product (q : A → ℕ) (hq : Function.Injective q)
    (hc : ∀ i j, c i j = c j i) (t : A → Bool) (m : Matching (Fiber t false)) :
    ∏ i, factorAt q x c (closeAll ⟨t,m⟩) i =
      (∏ i : Fiber t true, x i.val) * weight (restricted c t false) m := by
  rw [← Fintype.prod_fiberwise t,Fintype.prod_bool]
  congr 1
  · apply prod_congr rfl
    intro i _
    simp [factorAt,closeAll,closePairs,i.property]
  rw [← oriented_product (fun i : Fiber t false => q i.val) (hq.comp Subtype.val_injective)
    (fun a b => hc a.val b.val)]
  apply prod_congr rfl
  intro i _
  have hn : (m.val i).val ≠ i.val := fun h => partner_ne m i (Subtype.ext h)
  simp only [factorAt,closeAll,closed,ite_eq_right hn]
  rfl

lemma partial_orientation (q : A → ℕ) (hq : Function.Injective q)
    (hc : ∀ i j, c i j = c j i) (f : PartialMatching A) :
    (∏ i, factorAt q x c f i) = partialWeight x c f := by
  obtain ⟨⟨t,m⟩,rfl⟩ := close_surj f
  rw [partialWeight,partial_product q hq hc,partial_product slotNumber slot_inj hc]

end Chaos

end Subthree.Frob.Residual.Retain
