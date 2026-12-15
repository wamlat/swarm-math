import Subthree.ChaosMixedReference

/-! Separate the marked slots. A pure tensor on an arbitrary finite set is still one homogeneous component. -/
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

def marked (t : A → Bool) : Fiber t true ⊕ Fiber t false ≃ A where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i := if h : t i = true then .inl ⟨i,h⟩ else .inr ⟨i,by cases e : t i <;> simp_all⟩
  left_inv i := by
    rcases i with i|i <;> simp [i.property]
  right_inv i := by dsimp only; split <;> rfl

lemma pure_component (A K : Type) [Fintype A] [DecidableEq A] [Fintype K] [DecidableEq K] :
    Component (Fintype.card A) 1 (fun w : Vec K => word (fun _ : A => w)) := by
  let e := Fintype.equivFin A
  let r := e.arrowCongr (Equiv.refl K)
  refine ⟨zero_le_one,selector r,select_op r.injective,?_⟩
  intro w
  ext u v
  cases v
  rw [select_entry]
  exact e.symm.prod_comp (fun a => w (u a) ()) |>.symm

end Chaos

end Subthree.Frob.Residual.Retain
