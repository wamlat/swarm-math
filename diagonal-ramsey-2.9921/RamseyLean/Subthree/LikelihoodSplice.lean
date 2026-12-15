import Subthree.RunLikelihoodTensor

/-! Contract the two middle indices of a matrix tensor product against a fixed matrix. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Localize (prodVec productRows kron_product)
open scoped Classical
variable {L : Type} [Fintype L] {p q d e r₁ r₂ : ℕ} {a c : ℝ}
  {x : V → Vec I} {z : V → Vec J} {u : V → Vec K} {v : V → Vec L}
open Quad (vectorize vectorize_norm flatten)
variable {P S : Matrix I I ℝ} {T : V → Matrix I I ℝ} {y : V → Vec (I × I)}

def spliceIndex (I : Type) : (I × I) × (I × I) ≃ (I × I) × (I × I) where
  toFun s := ((s.1.1,s.2.1),(s.2.2,s.1.2))
  invFun s := ((s.1.1,s.2.2),(s.1.2,s.2.1))
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

def splice (P : Matrix I I ℝ) : Matrix (I × I) ((I × I) × (I × I)) ℝ :=
  Matrix.of fun s t => if (t.1.1,t.2.2) = s then P t.1.2 t.2.1 else 0

lemma splice_apply (P : Matrix I I ℝ) (y : Vec ((I × I) × (I × I))) :
    splice P * y = flat (spliceIndex I) y * vectorize P := by
  ext a b
  cases b
  rw [Matrix.mul_apply,← (spliceIndex I).sum_comp,Fintype.sum_prod_type]
  simp only [spliceIndex,Equiv.coe_fn_mk,splice,Matrix.of_apply,Prod.mk.eta,ite_mul,
    zero_mul,← ite_sum_zero,Finset.sum_ite_eq',mem_univ,ite_true,Matrix.mul_apply,flat,
    vectorize,Tensor.vec,mul_comm (P _ _)]

lemma splice_op (P : Matrix I I ℝ) : Op (splice P) ‖P‖ := by
  apply op_of_cols (norm_nonneg _)
  intro y
  rw [splice_apply]
  apply (op_of_frob _ _).trans_eq
  rw [flat_norm,vectorize_norm,mul_comm]

end Subthree.Frob.Residual.Retain
