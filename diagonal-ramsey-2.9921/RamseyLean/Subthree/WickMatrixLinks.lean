import Subthree.WickMatrixOpen

/-! Evaluate a fixed link in each of the open matrix contractions, with the other endpoint left free. -/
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

omit [DecidableEq K] in
lemma one_link (hp : Pᵀ = P) (hs : P*T = T) (ht : Tᵀ = T)
    (X : Vec K) (i : K) (a : Doubled (n+1)) :
    repeatSum (n+1) (entry T) (fun u => link P X i (doubledSlots u) a) =
      -(T * oneOpen P X T n) i () := by
  rcases a with ⟨s,r⟩
  rw [repeat_split _ _ r,Matrix.mul_apply,← endpoint_contract hs ht s i (fun k => oneOpen P X T n k ())]
  apply sum_congr rfl
  intro z _
  simp only [link_remove hp _ _ _ _ (expose_first s r),endpoint_first,endpoint_tail]
  rw [repeat_scale]
  rfl

omit [DecidableEq K] in
lemma two_link (hp : Pᵀ = P) (hs : P*T = T) (ht : Tᵀ = T)
    (X : Vec K) (i j : K) (a : Doubled (n+1)) :
    repeatSum (n+1) (entry T)
      (fun u => link P X i (headSlot j (doubledSlots u)) (.inr a)) =
      -(T * (twoOpen P X T n)ᵀ) i j := by
  rcases a with ⟨s,r⟩
  rw [repeat_split _ _ r,Matrix.mul_apply,← endpoint_contract hs ht s i (fun k => (twoOpen P X T n)ᵀ k j)]
  apply sum_congr rfl
  intro z _
  simp only [link_remove hp _ _ _ _ (extra_first s r),extra_tail]
  simp only [headSlot,Sum.elim_inr,endpoint_first]
  rw [repeat_scale]
  rfl

end Chaos

end Subthree.Frob.Residual.Retain
