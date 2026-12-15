import Subthree.LikelihoodTrace

/-! Record the degree and cost of a homogeneous observable independently of the choice of tensor representing it. -/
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

def Observable (x : V → Vec I) (z : V → Vec J) (n : ℝ) (d p q : ℕ) (b : ℝ)
    (f : V → Vec K → ℝ) : Prop :=
  ∃ U : V → Vec (Fin d → K), Realizes x z n p q b U f

omit [Fintype V] in
lemma Observable.mul {f g : V → Vec K → ℝ}
    (h : Observable x z n d p q b f) (k : Observable x z n e r₁ r₂ c g) (hn : 0 ≤ n) :
    Observable x z n (d+e) (p+r₁) (q+r₂) (b*c) (fun i w => f i w * g i w) := by
  obtain ⟨_,hu⟩ := h
  obtain ⟨_,hv⟩ := k
  exact ⟨_,hu.mul hv hn⟩

omit [Fintype V] in
lemma observable_linear (x : V → Vec I) (z : V → Vec J) (n : ℝ) (hr : Op R 1) :
    Observable x z n 1 1 0 1 (fun i w => √n * ⟪R*w,x i⟫) := by
  have he := (((form_linear x z).push (Op.transpose hr zero_le_one) zero_le_one).pull
    (Equiv.funUnique (Fin 1) K)).smul (√n)
  refine ⟨_,he.weaken ?_,?_⟩
  · simp [abs_of_nonneg (sqrt_nonneg _)]
  intro i w
  simp only [real_inner_smul_right,eval_one]

end Subthree.Frob.Residual.Retain
