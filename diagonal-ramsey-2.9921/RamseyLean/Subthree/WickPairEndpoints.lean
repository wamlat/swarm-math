import Subthree.WickPairOrder

/-! Compute the remaining coordinate list after one endpoint has been removed. -/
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

def endpoint (z : K × K) (s : Bool) : K := if s then z.1 else z.2

def doubledSlots (u : Fin n → K × K) (a : Doubled n) := endpoint (u a.2) a.1

omit [Fintype K] [DecidableEq K] in
lemma endpoint_first (s : Bool) (r : Fin (n+1)) (z : K × K) (u : Fin n → K × K) :
    doubledSlots (extendAt r z u) (s,r) = endpoint z s := by
  simp only [doubledSlots,extend_same]

omit [Fintype K] [DecidableEq K] in
lemma endpoint_tail (s : Bool) (r : Fin (n+1)) (z : K × K) (u : Fin n → K × K) :
    doubledSlots (extendAt r z u) ∘ rest (exposePair s r) =
      headSlot (endpoint z (!s)) (doubledSlots u) := by
  funext a
  rcases a with _|a
  · rw [Function.comp_apply,rest,expose_next,endpoint_first]
    rfl
  rw [Function.comp_apply,rest,expose_rest]
  simp only [doubledSlots,extend_other,headSlot,Sum.elim_inr]

lemma extra_first (s : Bool) (r : Fin (n+1)) : extraPair s r (.inl ()) = .inr (s,r) :=
  congrArg Sum.inr (expose_first s r)

omit [Fintype K] [DecidableEq K] in
lemma extra_tail (s : Bool) (r : Fin (n+1)) (z : K × K) (u : Fin n → K × K) (j : K) :
    headSlot j (doubledSlots (extendAt r z u)) ∘ rest (extraPair s r) =
      headSlot j (headSlot (endpoint z (!s)) (doubledSlots u)) := by
  rw [← endpoint_tail s r z u]
  funext a
  cases a <;> rfl

end Chaos

end Subthree.Frob.Residual.Retain
