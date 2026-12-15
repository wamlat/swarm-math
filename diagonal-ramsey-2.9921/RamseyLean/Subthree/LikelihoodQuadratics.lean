import Subthree.LikelihoodObservable

/-! The row quadratic form and its centering trace have the correct normalization at every matrix power. -/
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

lemma sqrt_power_eq (hn : 0 ≤ n) (p : ℕ) : √(n^p) = (√n)^p := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity),Real.sq_sqrt (by positivity),
    ← pow_mul,mul_comm p,pow_mul,Real.sq_sqrt hn]

omit [Fintype V] in
lemma observable_quadratic [DecidableEq I] (x : V → Vec J) (z : V → Vec (I × I))
    (h : ∀ i, T i = -flatten (z i)) (hp : ∀ i, P * T i = T i)
    (hn : 0 ≤ n) (hb : ‖P‖ ≤ b * √n) (hr : Op R 1) (d : ℕ) :
    Observable x z n 2 0 (d+1) (b^d)
      (fun i (w : Vec K) => √n * ⟪R*w,((T i)^(d+1))*(R*w)⟫) := by
  have ht : Op Rᵀ 1 := Op.transpose hr zero_le_one
  have hg := ((matrix_power x z h hp d).push
    (Quad.kron_op ht ht zero_le_one zero_le_one) (by norm_num)).pull (finTwoArrowEquiv K)
  refine ⟨_,(hg.smul (√n)).weaken ?_,?_⟩
  · rw [abs_of_nonneg (sqrt_nonneg _),mul_one,one_mul,Nat.zero_add,sqrt_power_eq hn]
    apply (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb d)
      (Real.sqrt_nonneg _)).trans_eq
    rw [mul_pow,pow_succ]
    ring
  intro i w
  simp only [real_inner_smul_right,eval_two]

omit [Fintype V] in
lemma observable_trace [DecidableEq I] (K : Type) [Fintype K] (x : V → Vec J) (z : V → Vec (I × I))
    (h : ∀ i, T i = -flatten (z i)) (hp : ∀ i, P * T i = T i) (hs : Pᵀ = P)
    (hn : 0 ≤ n) (hb : ‖P‖ ≤ b * √n) (d : ℕ) :
    Observable x z n 0 0 (d+1) (b^(d+1))
      (fun i (_ : Vec K) => ((T i)^(d+1)).trace) := by
  have hu := (matrix_power x z h hp d).push (traceMap_op (K := K) P) (norm_nonneg _)
  refine ⟨_,hu.weaken ?_,?_⟩
  · rw [← pow_succ',Nat.zero_add,sqrt_power_eq hn,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hb _
  intro i w
  exact (eval_trace w P _ hs (power_supported hp d i)).symm

end Subthree.Frob.Residual.Retain
