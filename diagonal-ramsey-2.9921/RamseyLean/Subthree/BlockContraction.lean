import Subthree.CoefficientIncrement

/-! Fixing one factor of a tensor product gives a linear map on the other factor. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

def flipKey (e : I × J ≃ K) := (Equiv.prodComm J I).trans e

def front (Z : Matrix L K ℝ) (e : I × J ≃ K) : Matrix (L × J) I ℝ :=
  Matrix.of fun lj i => Z lj.1 (e (i,lj.2))

def fixLeft (Z : Matrix L K ℝ) (e : I × J ≃ K) (v : Vec I) : Matrix L J ℝ :=
  Matrix.of fun l j => (front Z e*v) (l,j) ()

omit [Fintype L] in
lemma fix_action (Z : Matrix L K ℝ) (e : I × J ≃ K) (v : Vec I) (u : Vec J) :
    fixLeft Z e v*u = Z*Tensor.box e v u := by
  ext l j
  cases j
  rw [Matrix.mul_apply,Matrix.mul_apply,← e.sum_comp,Fintype.sum_prod_type,sum_comm]
  apply sum_congr rfl
  intro q _
  simp only [fixLeft,front,Matrix.of_apply,Matrix.mul_apply,sum_mul,Tensor.box,
    Tensor.vec,Equiv.symm_apply_apply,mul_assoc]

omit [Fintype I] [Fintype J] [Fintype K] in
lemma flip_box (e : I × J ≃ K) (v : Vec I) (u : Vec J) :
    Tensor.box (flipKey e) u v = Tensor.box e v u := by
  ext k
  exact mul_comm _ _

omit [Fintype L] in
lemma fix_action' (Z : Matrix L K ℝ) (e : I × J ≃ K) (v : Vec I) (u : Vec J) :
    fixLeft Z (flipKey e) u*v = Z*Tensor.box e v u := by
  rw [fix_action,flip_box]

omit [Fintype K] in
lemma fix_norm (Z : Matrix L K ℝ) (e : I × J ≃ K) (v : Vec I) :
    ‖fixLeft Z e v‖^2 = ‖front Z e*v‖^2 := by
  rw [norm_square,squares,Fintype.sum_prod_type]
  rfl

end Slots

end Subthree.Frob
