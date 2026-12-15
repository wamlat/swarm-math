import Subthree.WickPartialRecursion

/-! Evaluate a Wick entry on a list of coordinates and expand at its first slot. -/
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

def evaluate (P : Matrix K K ℝ) (X : Vec K) (u : A → K) :=
  shifted (fun a => X (u a) ()) (fun a b => -P (u a) (u b))

def headSlot (i : K) (u : A → K) : Unit ⊕ A → K := Sum.elim (fun _ => i) u

def link (P : Matrix K K ℝ) (X : Vec K) (i : K) (u : A → K) (a : A) :=
  let z := headSlot i u
  slice (fun a => X (z a) ()) (fun a b => -P (z a) (z b)) (.inl ()) (.inr a)

omit [DecidableEq K] [Fintype K] [Fintype A] [DecidableEq A] in
lemma eval_symm (hp : Pᵀ = P) (u : A → K) :
    ∀ a b, -P (u a) (u b) = -P (u b) (u a) := by
  intro a b
  exact congrArg Neg.neg (congrFun (congrFun hp (u b)) (u a))

omit [Fintype K] [DecidableEq K] in
lemma eval_rename (hp : Pᵀ = P) (e : A ≃ B) {u : A → K} {w : B → K}
    (he : ∀ a, u a = w (e a)) : evaluate P X u = evaluate P X w :=
  shifted_congr e (eval_symm hp w) (by simp [he])
    (by simp [he])

omit [Fintype K] [DecidableEq K] in
lemma eval_head (hp : Pᵀ = P) (X : Vec K) (i : K) (u : A → K) :
    evaluate P X (headSlot i u) = X i () * evaluate P X u + ∑ a, link P X i u a := by
  have hs := eval_symm hp (headSlot i u)
  rw [evaluate,shifted_slice hs (.inl ()),Fintype.sum_sum_type,Fintype.sum_unique,
    slice_single hs (Equiv.refl (Unit ⊕ A)) (i := .inl ()) rfl]
  rfl

end Chaos

end Subthree.Frob.Residual.Retain
