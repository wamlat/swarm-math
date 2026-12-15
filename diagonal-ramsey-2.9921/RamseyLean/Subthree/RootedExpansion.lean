import Subthree.RootedCrossing

/-! A finite decomposition indexed by the block of a distinguished slot. -/
noncomputable section
namespace Subthree.Frob.Tensor.Rooted
open Real Filter Finset _root_.Matrix Ultra Overlaps
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology Classical
variable {I J : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  {A B C D E : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E]

def choices (a : A) := univ.filter fun p : A → Prop => p a

lemma eligible (a : A) (p : A → Prop) : p ∈ choices a ↔ p a := by simp [choices]

theorem expansion (a : A) (z : Space (Slots A I)) :
    z = ∑ p ∈ choices a, proj (Equiv.sumCompl p) z := by
  apply sub_eq_zero.mp
  apply Misses.zero (a := a)
  intro p hp x y hx
  rw [inner_sub_left,sum_inner,sum_eq_single_of_mem p ((eligible a p).mpr hp)]
  · rw [proj_test _ _ (member _ hx y),sub_self]
  intro q hq hne
  have hu := (eligible a q).mp hq
  have ht : image (combine (Equiv.sumCompl p) x y) ∈ (block I (Equiv.sumCompl q))ᗮ :=
    perpendicular _ fun _ v hv => crossing hp hu hne.symm y hx v hv
  exact (Submodule.mem_orthogonal _ _).mp ht _ (proj_mem _ z)

theorem moment_split (a : A) (u v : Space (Slots A I)) :
    ⟪u,v⟫ = ∑ p ∈ choices a, ⟪proj (Equiv.sumCompl p) u,v⟫ := by
  conv_lhs => rw [expansion a u]
  rw [sum_inner]

end Subthree.Frob.Tensor.Rooted
