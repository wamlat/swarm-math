import Subthree.LikelihoodSplice

/-! On pure matrix tensors the contraction inserts a support projection between the factors. -/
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

lemma splice_product (P S M : Matrix I I ℝ) :
    splice P * prodVec (vectorize S) (vectorize M) = vectorize (S*P*M) := by
  rw [splice_apply]
  ext ⟨i,j⟩ t
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,prodVec,box,Tensor.vec,Matrix.of_apply,
    Equiv.refl_symm,Equiv.refl_apply,flat,spliceIndex,Equiv.coe_fn_mk,vectorize,sum_mul]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  ring

omit [Fintype V] in
lemma Form.matrix_mul {x : V → Vec K} {M : V → Matrix I I ℝ} (hp : ∀ i, P * M i = M i)
    (h : Form x z p q b (fun i => vectorize (T i)))
    (g : Form x z r₁ r₂ c (fun i => vectorize (M i))) :
    Form x z (p+r₁) (q+r₂) (‖P‖ * (b*c)) (fun i => vectorize (T i * M i)) := by
  have ht := (h.tensor g).push (splice_op P) (norm_nonneg _)
  simp only [productRows,splice_product,Matrix.mul_assoc,hp] at ht
  exact ht

end Subthree.Frob.Residual.Retain
