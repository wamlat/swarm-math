import Subthree.WickRepeatSum

/-! A linear Wick contraction with one extra slot and the cost of matching it to a fixed vector factor. -/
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

omit [Fintype K] [DecidableEq K] in
lemma eval_empty [IsEmpty A] (hp : Pᵀ = P) (X : Vec K) (u : A → K) :
    evaluate P X u = 1 := by
  have h : Nonempty (PartialMatching A) := ⟨⟨id,fun _ => rfl⟩⟩
  let := uniqueOfSubsingleton (Classical.choice h)
  rw [evaluate,shifted_sum (eval_symm hp u),Fintype.sum_unique,partialWeight,Fintype.prod_empty]

def linearWick (P : Matrix K K ℝ) (X b : Vec K) (n : ℕ) :=
  repeatSum n (fun i => b i ()) (evaluate P X)

def openWick (P : Matrix K K ℝ) (X b : Vec K) (n : ℕ) (i : K) :=
  repeatSum n (fun j => b j ()) (fun u => evaluate P X (headSlot i u))

omit [DecidableEq K] in
lemma linear_link (hp : Pᵀ = P) (X b : Vec K) (i : K) (r : Fin (n+1)) :
    repeatSum (n+1) (fun j => b j ()) (fun u => link P X i u r) =
      -(P*b) i () * linearWick P X b n := by
  rw [repeat_split _ _ r,Matrix.mul_apply,← sum_neg_distrib,sum_mul]
  apply sum_congr rfl
  intro j _
  have he (u : Fin n → K) : extendAt r j u ∘ rest (firstFin r) = u := by
    funext d
    rw [Function.comp_apply,rest,firstFin_right,extend_other]
  simp only [link_remove hp _ _ _ _ (firstFin_left r),he,extend_same]
  rw [repeat_scale]
  unfold linearWick
  ring

end Chaos

end Subthree.Frob.Residual.Retain
