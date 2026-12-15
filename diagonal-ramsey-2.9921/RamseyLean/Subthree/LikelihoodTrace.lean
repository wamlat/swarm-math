import Subthree.LikelihoodSmallWords

/-! A final contraction against the support projection gives the trace of each positive power. -/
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

def traceMap (P : Matrix I I ℝ) : Matrix (Fin 0 → K) (I × I) ℝ :=
  Matrix.of fun _ ij => P ij.1 ij.2

lemma traceMap_op (P : Matrix I I ℝ) :
    Op (traceMap (K := K) P) ‖P‖ := by
  apply op_of_cols (norm_nonneg _)
  intro w
  apply (op_of_frob _ _).trans_eq
  have he : ‖traceMap (K := K) P‖^2 = ‖P‖^2 := by
    rw [norm_square,norm_square]
    simp [traceMap,Fintype.sum_prod_type]
  rw [sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)] at he
  rw [he]

lemma eval_trace (w : Vec K) (P M : Matrix I I ℝ) (hs : Pᵀ = P) (hp : P * M = M) :
    ⟪pureWord 0 w,traceMap P * vectorize M⟫ = M.trace := by
  have he : ⟪P,M⟫ = M.trace := by rw [inner_trace,hs,hp]
  rw [← he,entries,inner_entries]
  simp [pureWord,word,Tensor.vec,traceMap,Matrix.mul_apply,Fintype.sum_prod_type,vectorize]

omit [Fintype V] in
lemma power_supported [DecidableEq I] (hp : ∀ i, P * T i = T i) (d : ℕ) (i : V) :
    P * (T i)^(d+1) = (T i)^(d+1) := by
  rw [pow_succ',← Matrix.mul_assoc,hp]

end Subthree.Frob.Residual.Retain
