import Subthree.ChaosRenaming

/-! The pair sum of a disjoint union factors into the two sums. -/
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

def disjoint (c : A → A → ℝ) (u : B → B → ℝ) : A ⊕ B → A ⊕ B → ℝ
  | .inl a, .inl b => c a b
  | .inr a, .inr b => u a b
  | _, _ => 0

def side : A ⊕ B → Bool := Sum.elim (fun _ => true) (fun _ => false)

def leftFiber (A B : Type) : A ≃ Fiber (side (A := A) (B := B)) true :=
  Equiv.ofBijective (fun a => ⟨.inl a,rfl⟩)
    ⟨fun _ _ h => Sum.inl.inj (congrArg Subtype.val h),by
      rintro ⟨a,h⟩
      cases a with
      | inl a => exact ⟨a,rfl⟩
      | inr b => cases h⟩

def rightFiber (A B : Type) : B ≃ Fiber (side (A := A) (B := B)) false :=
  Equiv.ofBijective (fun b => ⟨.inr b,rfl⟩)
    ⟨fun _ _ h => Sum.inr.inj (congrArg Subtype.val h),by
      rintro ⟨a,h⟩
      cases a with
      | inr b => exact ⟨b,rfl⟩
      | inl a => cases h⟩

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
lemma disjoint_symm {u : B → B → ℝ}
    (hc : ∀ i j, c i j = c j i) (hu : ∀ i j, u i j = u j i) :
    ∀ i j, disjoint c u i j = disjoint c u j i := by
  rintro (i|i) (j|j)
  · exact hc i j
  · rfl
  · rfl
  exact hu i j


end Chaos

end Subthree.Frob.Residual.Retain
