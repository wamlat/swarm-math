import Subthree.ChaosSplit

/-! Split the slots with a specified color across the two summands. -/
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

def splitFiber (t : A → Bool) (u : B → Bool) (b : Bool) :
    Fiber t b ⊕ Fiber u b ≃ Fiber (Sum.elim t u) b where
  toFun
    | .inl i => ⟨.inl i.val,i.property⟩
    | .inr j => ⟨.inr j.val,j.property⟩
  invFun
    | ⟨.inl i,h⟩ => .inl ⟨i,h⟩
    | ⟨.inr j,h⟩ => .inr ⟨j,h⟩
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨i|j,h⟩ <;> rfl

lemma paired_restrict {v : B → B → ℝ}
    (hc : ∀ i j, c i j = c j i) (hv : ∀ i j, v i j = v j i)
    (t : A → Bool) (u : B → Bool) (b : Bool) :
    paired (restricted (disjoint c v) (Sum.elim t u) b) =
      paired (restricted c t b) * paired (restricted v u b) := by
  have hs := disjoint_symm hc hv
  rw [← paired_disjoint (fun i j => hc i.val j.val) (fun i j => hv i.val j.val)]
  symm
  apply paired_congr (splitFiber t u b) (fun i j => hs i.val j.val)
  rintro (i|i) (j|j) <;> rfl


end Chaos

end Subthree.Frob.Residual.Retain
