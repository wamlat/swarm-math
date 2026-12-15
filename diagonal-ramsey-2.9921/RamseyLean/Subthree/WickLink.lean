import Subthree.WickEvaluation

/-! Removing a pair gives one entry of the negative covariance times the Wick product of the remaining slots. -/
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
variable {p q n : ℕ} {P : Matrix K K ℝ} {X b : Vec K} {T : Matrix K K ℝ}

def twoHeads (A : Type) : Bool ⊕ A ≃ Unit ⊕ Unit ⊕ A where
  toFun
    | .inl true => .inl ()
    | .inl false => .inr (.inl ())
    | .inr a => .inr (.inr a)
  invFun
    | .inl _ => .inl true
    | .inr (.inl _) => .inl false
    | .inr (.inr a) => .inr a
  left_inv i := by rcases i with (_|_)|i <;> rfl
  right_inv i := by rcases i with _|(_|i) <;> rfl

omit [Fintype K] [DecidableEq K] in
theorem link_remove (hp : Pᵀ = P) (X : Vec K) (i : K) (u : A → K)
    (e : Unit ⊕ B ≃ A) {a : A} (ha : e (.inl ()) = a) :
    link P X i u a = -P i (u a) * evaluate P X (u ∘ rest e) := by
  let v := (twoHeads B).trans (Equiv.sumCongr (Equiv.refl Unit) e)
  exact slice_pair (x := fun a => X (headSlot i u a) ())
    (eval_symm hp (headSlot i u)) v (i := .inl ()) (j := .inr a) rfl (congrArg Sum.inr ha)

omit [Fintype K] [DecidableEq K] in
lemma eval_two (hp : Pᵀ = P) (X : Vec K) (i j : K) (u : A → K) :
    evaluate P X (headSlot i (headSlot j u)) =
      X i () * evaluate P X (headSlot j u) - P i j * evaluate P X u +
        ∑ a, link P X i (headSlot j u) (.inr a) := by
  rw [eval_head hp,Fintype.sum_sum_type,Fintype.sum_unique,
    link_remove hp X i _ (Equiv.refl _) (a := .inl ()) rfl,neg_mul,← add_assoc,← sub_eq_add_neg]
  rfl

end Chaos

end Subthree.Frob.Residual.Retain
