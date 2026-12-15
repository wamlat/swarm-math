import Subthree.WickOpenBase

/-! The open tensor recurrences. Each of the n+1 existing factors has two endpoints contributing the same contraction. -/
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
theorem one_rec (hp : Pᵀ = P) (hs : P*T = T) (ht : Tᵀ = T) (X : Vec K) (n : ℕ) :
    oneOpen P X T (n+1) = quadWick P X T (n+1) • X -
      (2*(n+1:ℝ)) • (T * oneOpen P X T n) := by
  ext i j
  cases j
  rw [oneOpen,Tensor.vec,Matrix.of_apply]
  simp only [eval_head hp]
  rw [repeat_add,repeat_scale,repeat_sum _ (fun a u => link P X i (doubledSlots u) a)]
  simp only [one_link hp hs ht X i,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    sum_const,card_univ,Doubled,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,quadWick]
  ring

omit [DecidableEq K] in
theorem two_rec (hp : Pᵀ = P) (hs : P*T = T) (ht : Tᵀ = T) (X : Vec K) (n : ℕ) :
    twoOpen P X T (n+1) =
      X * (oneOpen P X T (n+1))ᵀ - quadWick P X T (n+1) • P -
        (2*(n+1:ℝ)) • (T * twoOpen P X T n) := by
  ext i j
  conv_lhs => rw [twoOpen,Matrix.of_apply]
  simp only [eval_two hp]
  rw [repeat_add,repeat_sub,repeat_scale,repeat_scale,
    repeat_sum _ (fun a u => link P X i (headSlot j (doubledSlots u)) (.inr a))]
  simp only [two_link hp hs ht X i j,two_symm hp X T,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,
    sum_const,card_univ,Doubled,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,quadWick]
  conv_rhs => rw [Matrix.mul_apply,Fintype.sum_unique,Matrix.transpose_apply]
  simp only [oneOpen,Tensor.vec,Matrix.of_apply]
  ring

end Chaos

end Subthree.Frob.Residual.Retain
