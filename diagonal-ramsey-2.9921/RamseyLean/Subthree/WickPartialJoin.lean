import Subthree.WickPartialSlice

/-! After fixing one component of the pairing, all other slots carry an arbitrary involution. -/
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
variable {X : A ⊕ B → ℝ} {C : A ⊕ B → A ⊕ B → ℝ}

def joined (f : PartialMatching A) (g : PartialMatching B) : PartialMatching (A ⊕ B) :=
  ⟨Sum.map f.val g.val,by
    rintro (i|i)
    · exact congrArg Sum.inl (f.property i)
    exact congrArg Sum.inr (g.property i)⟩

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
lemma joined_inj (f : PartialMatching A) :
    Function.Injective (joined (B := B) f) := by
  intro g g' he
  apply Subtype.ext
  funext j
  exact Sum.inr.inj (congrFun (congrArg Subtype.val he) (.inr j))

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] in
lemma joined_range (f : PartialMatching A) (r : PartialMatching (A ⊕ B))
    (h : ∀ i, r.val (.inl i) = .inl (f.val i)) : r ∈ Set.range (joined f) := by
  have hi (j : B) : ∃ k, r.val (.inr j) = .inr k := by
    cases he : r.val (.inr j) with
    | inr k => exact ⟨k,rfl⟩
    | inl i =>
      have hx := r.property (.inr j)
      rw [he,h] at hx
      contradiction
  choose g hg using hi
  have hv : Function.Involutive g := by
    intro j
    have hx := r.property (.inr j)
    rw [hg,hg] at hx
    exact Sum.inr.inj hx
  refine ⟨⟨g,hv⟩,Subtype.ext ?_⟩
  funext j
  cases j with
  | inl i => exact (h i).symm
  | inr i => exact (hg i).symm

end Chaos

end Subthree.Frob.Residual.Retain
