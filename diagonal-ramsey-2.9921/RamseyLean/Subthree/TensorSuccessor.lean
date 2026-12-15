import Subthree.RelabelOperator

/-! Multiply one more linear factor into a homogeneous tensor evaluation. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

variable {n : ℕ}

def consKey (K : Type) (n : ℕ) : K × (Fin n → K) ≃ (Fin (n+1) → K) :=
  Fin.consEquiv (fun _ : Fin (n+1) => K)

omit [Fintype K] in
lemma power_cons (z : Vec K) (i : K) (l : Fin n → K) :
    Tensor.pull (consKey K n) (tensorPower (n+1) z) (i,l) () =
      z i () * tensorPower n z l () := by
  change (∏ a : Fin (n+1), z (Fin.cons (α := fun _ => K) i l a) ()) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ]
  rfl

omit [Fintype I] [Fintype J] in
lemma product_action (X : Matrix I K ℝ) (Y : Matrix J (Fin n → K) ℝ)
    (z : Vec K) (i : I) (j : J) :
    (Quad.kron X Y * Tensor.pull (consKey K n) (tensorPower (n+1) z)) (i,j) () =
      (X*z) i () * (Y*tensorPower n z) j () := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.mul_apply,Matrix.mul_apply,sum_mul]
  apply sum_congr rfl
  intro q _
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  rw [power_cons]
  exact mul_mul_mul_comm _ _ _ _

def nextMap (e : I × J ≃ L) (X : Matrix I K ℝ) (Y : Matrix J (Fin n → K) ℝ) :=
  relabel (Quad.kron X Y) e (consKey K n)

omit [Fintype I] [Fintype J] [Fintype L] in
lemma next_apply (e : I × J ≃ L) (X : Matrix I K ℝ) (Y : Matrix J (Fin n → K) ℝ)
    (z : Vec K) (i : I) (j : J) :
    (nextMap e X Y*tensorPower (n+1) z) (e (i,j)) () =
      (X*z) i () * (Y*tensorPower n z) j () := by
  rw [nextMap,relabel_entry,product_action]

lemma next_op (e : I × J ≃ L) {X : Matrix I K ℝ} {Y : Matrix J (Fin n → K) ℝ}
    (hx : Op X a) (hy : Op Y b) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Op (nextMap e X Y) (a*b) :=
  relabel_op (Quad.kron_op hx hy ha hb) (mul_nonneg ha hb) _ _

end Slots

end Subthree.Frob
