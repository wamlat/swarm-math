import Subthree.WickMatrixLinks

/-! Empty contractions and symmetry of the tensor with two remaining slots. -/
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
lemma one_zero (hp : Pᵀ = P) (X : Vec K) (T : Matrix K K ℝ) :
    oneOpen P X T 0 = X := by
  ext i j
  cases j
  simp only [oneOpen,Tensor.vec,Matrix.of_apply,repeat_empty,eval_head hp,eval_empty hp,
    Fintype.sum_empty,mul_one,add_zero]

omit [DecidableEq K] in
lemma two_zero (hp : Pᵀ = P) (X : Vec K) (T : Matrix K K ℝ) :
    twoOpen P X T 0 = X * Xᵀ - P := by
  ext i j
  rw [Matrix.sub_apply,Matrix.mul_apply,Fintype.sum_unique]
  simp only [twoOpen,Matrix.of_apply,repeat_empty,eval_two hp,eval_head hp,eval_empty hp,
    Fintype.sum_empty,mul_one,add_zero]
  rfl

omit [DecidableEq K] in
lemma two_symm (hp : Pᵀ = P) (X : Vec K) (T : Matrix K K ℝ) (n : ℕ) :
    (twoOpen P X T n)ᵀ = twoOpen P X T n := by
  ext i j
  rw [Matrix.transpose_apply,twoOpen,Matrix.of_apply,Matrix.of_apply]
  apply repeat_congr
  intro u
  let e := (twoHeads (Doubled n)).symm.trans
    ((Equiv.sumCongr (orient false) (Equiv.refl _)).trans (twoHeads _))
  apply eval_rename hp e
  rintro (_|(_|_)) <;> rfl

end Chaos

end Subthree.Frob.Residual.Retain
