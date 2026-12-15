import Subthree.LikelihoodQuadratics

/-! Read either block of the direct sum by a contraction. -/
noncomputable section
namespace Subthree.Frob.Residual.Retain
open Overlaps Real Filter Finset Ultra Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open _root_.Matrix
variable {I J K A W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype A]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V}
  {n r ε δ C t b : ℝ} {X Y : Matrix I J ℝ}
open Ent.Normal (pairVec pair_inner pair_norm)
open Localize (stacked stacked_kernel)
open scoped Classical
variable {P : Matrix I I ℝ} {Q : Matrix J J ℝ} {y : W → Vec I} {z : W → Vec J}
open Localize (whitening retained white_covariance whitening_op Isotropic multiplier)
variable {x : W → Vec K}
open Localize (prodVec productRows kron_product)
variable {ρ σ : Weights W} {B : W → V → ℝ}
open Pivot (column column_analysis)
variable [DecidableEq I] [DecidableEq J]

def readLeft (I J : Type) [DecidableEq I] : Matrix I (I ⊕ J) ℝ :=
  Matrix.of fun i => Sum.elim (fun k => if i = k then 1 else 0) (fun _ => 0)

def readRight (I J : Type) [DecidableEq J] : Matrix J (I ⊕ J) ℝ :=
  Matrix.of fun j => Sum.elim (fun _ => 0) (fun k => if j = k then 1 else 0)

omit [DecidableEq J] in
lemma read_left (u : Vec I) (v : Vec J) : readLeft I J * pairVec u v = u := by
  ext i
  simp [readLeft,pairVec,Matrix.mul_apply,Fintype.sum_sum_type,ite_mul]
  rfl

omit [DecidableEq I] in
lemma read_right (u : Vec I) (v : Vec J) : readRight I J * pairVec u v = v := by
  ext i
  simp [readRight,pairVec,Matrix.mul_apply,Fintype.sum_sum_type,ite_mul]
  rfl

lemma read_norm (w : Vec (I ⊕ J)) :
    ‖readLeft I J*w‖^2 + ‖readRight I J*w‖^2 = ‖w‖^2 := by
  let u : Vec I := Matrix.of fun i => w (.inl i)
  let v : Vec J := Matrix.of fun j => w (.inr j)
  have he : w = pairVec u v := by ext i; cases i <;> rfl
  rw [he,read_left,read_right,pair_norm]

omit [DecidableEq J] in
lemma readLeft_op : Op (readLeft I J) 1 := by
  apply op_of_cols zero_le_one
  intro w
  rw [one_mul]
  exact le_of_sq_le_sq ((le_add_of_nonneg_right (sq_nonneg _)).trans_eq (read_norm w))
    (norm_nonneg _)

omit [DecidableEq I] in
lemma readRight_op : Op (readRight I J) 1 := by
  apply op_of_cols zero_le_one
  intro w
  rw [one_mul]
  exact le_of_sq_le_sq ((le_add_of_nonneg_left (sq_nonneg _)).trans_eq (read_norm w))
    (norm_nonneg _)

end Subthree.Frob.Residual.Retain
