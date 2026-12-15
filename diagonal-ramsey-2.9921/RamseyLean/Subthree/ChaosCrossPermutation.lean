import Subthree.ChaosWickCross

/-! Either a pairing joins two left slots or it is the graph of a permutation from left to right. -/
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
open MeasureTheory Regular
variable {P : Matrix K K ℝ} {m : Matching (A ⊕ A)}

def Joins (m : Matching (A ⊕ A)) (σ : Equiv.Perm A) :=
  ∀ a, m.val (.inl a) = .inr (σ a)

omit [DecidableEq A] in
theorem pairing_dichotomy (m : Matching (A ⊕ A)) :
    (∃ a b, m.val (.inl a) = .inl b) ∨ ∃ σ, Joins m σ := by
  by_cases h : ∀ a : A, ∃ b, m.val (.inl a) = .inr b
  · choose g hg using h
    have hi : Function.Injective g := by
      intro a b he
      have hh : m.val (.inl a) = m.val (.inl b) := by rw [hg,hg,he]
      exact Sum.inl.inj ((show Function.Involutive m.val from partner_twice m).injective hh)
    exact Or.inr ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hi),hg⟩
  obtain ⟨a,ha⟩ := not_forall.mp h
  cases h' : m.val (.inl a) with
  | inl b => exact Or.inl ⟨a,b,h'⟩
  | inr b => exact (ha ⟨b,h'⟩).elim

omit [DecidableEq K] [Fintype K] [DecidableEq A] [DecidableEq B] [Fintype A] [Fintype B] in
lemma across_symm (hp : Pᵀ = P) (t : A → K) (u : B → K) :
    ∀ i j, across P t u i j = across P t u j i := by
  have hs (i j : K) : P i j = P j i := congrArg (fun X => X j i) hp
  rintro (i|i) (j|j)
  · rfl
  · exact hs _ _
  · exact hs _ _
  rfl


end Chaos

end Subthree.Frob.Residual.Retain
