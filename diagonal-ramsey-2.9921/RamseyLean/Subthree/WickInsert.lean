import Subthree.WickLink

/-! Expose one coordinate of a tensor power and split its coefficient out of the product. -/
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

def firstFin (r : Fin (n+1)) : Unit ⊕ Fin n ≃ Fin (n+1) :=
  ((Equiv.sumComm Unit (Fin n)).trans (Equiv.optionEquivSumPUnit (Fin n)).symm).trans
    (finSuccEquiv' r).symm

lemma firstFin_left (r : Fin (n+1)) : firstFin r (.inl ()) = r :=
  finSuccEquiv'_symm_none r

lemma firstFin_right (r : Fin (n+1)) (d : Fin n) : firstFin r (.inr d) = r.succAbove d :=
  finSuccEquiv'_symm_some r d

def extendAt (r : Fin (n+1)) (z : K) (u : Fin n → K) :=
  Fin.insertNthEquiv (fun _ => K) r (z,u)

omit [Fintype K] [DecidableEq K] in
lemma extend_same (r : Fin (n+1)) (z : K) (u : Fin n → K) : extendAt r z u r = z :=
  Fin.insertNth_apply_same (α := fun _ => K) _ _ _

omit [Fintype K] [DecidableEq K] in
lemma extend_other (r : Fin (n+1)) (z : K) (u : Fin n → K) (d : Fin n) :
    extendAt r z u (r.succAbove d) = u d :=
  Fin.insertNth_apply_succAbove (α := fun _ => K) _ _ _ _

def repeatSum (n : ℕ) (k : K → ℝ) (f : (Fin n → K) → ℝ) :=
  ∑ u : Fin n → K, (∏ i, k (u i)) * f u

omit [DecidableEq K] in
theorem repeat_split (k : K → ℝ) (f : (Fin (n+1) → K) → ℝ) (r : Fin (n+1)) :
    repeatSum (n+1) k f =
      ∑ z, k z * repeatSum n k (fun u => f (extendAt r z u)) := by
  unfold repeatSum
  rw [← (Fin.insertNthEquiv (fun _ => K) r).sum_comp,Fintype.sum_prod_type]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [Fin.prod_univ_succAbove _ r]
  simp only [extendAt,Fin.insertNthEquiv_apply,Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove,mul_assoc]

end Chaos

end Subthree.Frob.Residual.Retain
