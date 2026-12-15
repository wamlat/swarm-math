import Subthree.WickLinearOpen

/-! Peel a vector slot and sum its single and paired contributions. -/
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
lemma linear_zero (hp : Pᵀ = P) (X b : Vec K) : linearWick P X b 0 = 1 := by
  rw [linearWick,repeat_empty,eval_empty hp]

omit [DecidableEq K] in
lemma open_zero (hp : Pᵀ = P) (X b : Vec K) (i : K) : openWick P X b 0 i = X i () := by
  rw [openWick,repeat_empty,eval_head hp,eval_empty hp,Fintype.sum_empty,mul_one,add_zero]

omit [DecidableEq K] in
lemma open_step (hp : Pᵀ = P) (X b : Vec K) (i : K) (n : ℕ) :
    openWick P X b (n+1) i = X i () * linearWick P X b (n+1) -
      (n+1:ℝ) * (P*b) i () * linearWick P X b n := by
  simp only [openWick,eval_head hp]
  rw [repeat_add,repeat_scale,
    repeat_sum _ (fun r u => link P X i u r)]
  simp only [linear_link hp X b i,sum_const,card_univ,Fintype.card_fin,Nat.cast_add,
    Nat.cast_one,nsmul_eq_mul,linearWick]
  ring

omit [DecidableEq K] in
lemma linear_split (hp : Pᵀ = P) (X b : Vec K) (n : ℕ) :
    linearWick P X b (n+1) = ∑ i, b i () * openWick P X b n i := by
  rw [linearWick,repeat_split _ _ 0]
  apply sum_congr rfl
  intro i _
  congr 1
  apply repeat_congr
  intro u
  symm
  apply eval_rename hp (firstFin 0)
  rintro (_|d)
  · rw [firstFin_left,extend_same]; rfl
  rw [firstFin_right,extend_other]
  rfl

end Chaos

end Subthree.Frob.Residual.Retain
