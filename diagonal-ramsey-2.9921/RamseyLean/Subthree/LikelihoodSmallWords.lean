import Subthree.LikelihoodPowers

/-! One and two row slots give the linear and uncentered quadratic observables. -/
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
variable {R : Matrix I K ℝ}

omit [Fintype K] in
lemma pure_one (w : Vec K) :
    pureWord 1 w = pull (Equiv.funUnique (Fin 1) K) w := by
  ext i
  simp [pureWord,word,Tensor.vec,pull,Equiv.funUnique_apply]

omit [Fintype K] in
lemma pure_two (w : Vec K) :
    pureWord 2 w = pull (finTwoArrowEquiv K) (Quad.lifted w) := by
  ext i
  simp [pureWord,word,Tensor.vec,pull,Fin.prod_univ_two,finTwoArrowEquiv,
    Quad.lifted,vectorize,Matrix.mul_apply]

lemma eval_one (R : Matrix I K ℝ) (w : Vec K) (u : Vec I) :
    ⟪pureWord 1 w,pull (Equiv.funUnique (Fin 1) K) (Rᵀ*u)⟫ = ⟪R*w,u⟫ := by
  rw [pure_one,pull_inner,move_left]

lemma eval_two (R : Matrix I K ℝ) (w : Vec K) (M : Matrix I I ℝ) :
    ⟪pureWord 2 w,pull (finTwoArrowEquiv K) (Quad.kron Rᵀ Rᵀ * vectorize M)⟫ =
      ⟪R*w,M*(R*w)⟫ := by
  rw [pure_two,pull_inner,real_inner_comm,move_left,Quad.kron_transpose,
    Matrix.transpose_transpose,lifted_product,kron_product,← lifted_product,Quad.lifted_form]

end Subthree.Frob.Residual.Retain
