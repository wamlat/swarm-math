import Subthree.WickPartialFactor

/-! Remove a whole orbit from the Wick sum once the partner of its first slot is known. -/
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

lemma slice_orbit (hc : ∀ i j, C i j = C j i) (f : PartialMatching A)
    (a : A) (ha : ∀ i, i = a ∨ i = f.val a) :
    slice X C (.inl a) (.inl (f.val a)) =
      partialWeight (restrictSlot X Sum.inl) (restrictPair C Sum.inl) f *
        shifted (restrictSlot X Sum.inr) (restrictPair C Sum.inr) := by
  have hv (i j : B) : restrictPair C Sum.inr i j = restrictPair C Sum.inr j i := hc _ _
  rw [shifted_sum hv,mul_sum,slice]
  symm
  apply Fintype.sum_of_injective (joined f) (joined_inj f)
  · intro r hr
    apply ite_eq_right
    intro h
    apply hr (joined_range f r ?_)
    intro i
    rcases ha i with rfl|rfl
    · exact h
    rw [f.property,← h,r.property]
  intro g
  rw [ite_eq_left (by rfl),joined_weight hc]

def sole : PartialMatching Unit := ⟨id,fun _ => rfl⟩

def swapBoth : PartialMatching Bool := ⟨Bool.not,Bool.not_not⟩

lemma sole_weight (x : Unit → ℝ) (c : Unit → Unit → ℝ) : partialWeight x c sole = x () := by
  simp [partialWeight,sole,factorAt]

lemma swap_weight {c : Bool → Bool → ℝ} (hc : ∀ i j, c i j = c j i) (x : Bool → ℝ) :
    partialWeight x c swapBoth = c true false := by
  have hu := side_ne slot_inj (f := Bool.not) (by decide) true
  simp only [partialWeight,Fintype.prod_bool,swapBoth,factorAt,Bool.not_true,Bool.not_false,
    Bool.false_eq_true,Bool.true_eq_false,ite_false] at *
  rcases hu with h|h
  · rw [ite_eq_left h,ite_eq_right (not_lt.mpr h.le),mul_one]
  rw [ite_eq_right (not_lt.mpr h.le),ite_eq_left h,one_mul,hc]

end Chaos

end Subthree.Frob.Residual.Retain
