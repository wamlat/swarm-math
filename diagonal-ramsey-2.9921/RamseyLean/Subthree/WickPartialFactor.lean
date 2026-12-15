import Subthree.WickPartialJoin

/-! Splitting off the prescribed component of an involution factors its contribution to the sum. -/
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

def restrictSlot (x : B → ℝ) (e : A → B) := fun i => x (e i)
def restrictPair (v : B → B → ℝ) (e : A → B) := fun i j => v (e i) (e j)

lemma joined_weight (hc : ∀ i j, C i j = C j i) (f : PartialMatching A) (g : PartialMatching B) :
    partialWeight X C (joined f g) =
      partialWeight (restrictSlot X Sum.inl) (restrictPair C Sum.inl) f *
      partialWeight (restrictSlot X Sum.inr) (restrictPair C Sum.inr) g := by
  rw [partialWeight,Fintype.prod_sum_type,
    ← partial_orientation _ ((slot_inj (A := A ⊕ B)).comp Sum.inl_injective)
      (show ∀ i j, restrictPair C Sum.inl i j = restrictPair C Sum.inl j i from fun _ _ => hc _ _) f,
    ← partial_orientation _ ((slot_inj (A := A ⊕ B)).comp Sum.inr_injective)
      (show ∀ i j, restrictPair C Sum.inr i j = restrictPair C Sum.inr j i from fun _ _ => hc _ _) g]
  simp only [factorAt,joined,Sum.map_inl,Sum.map_inr,Sum.inl.injEq,Sum.inr.injEq,
    Function.comp_apply,restrictSlot,restrictPair]
  rfl

end Chaos

end Subthree.Frob.Residual.Retain
