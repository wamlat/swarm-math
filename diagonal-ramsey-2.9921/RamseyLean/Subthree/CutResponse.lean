import Subthree.ProjectionCoefficients

/-! The response of an arbitrary row matrix, including spectral cuts
of a label matrix. It agrees with the negative adjoint on labels. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Signs
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {R : W → V → ℝ} {X : Matrix W I ℝ}
  {s a b c d u η : ℝ}
variable {f : W → I → ℝ} {n k : ℕ} {C : ℝ}

def response (μ : Weights W) (R : W → V → ℝ) (X : Matrix W I ℝ) (y : V) (l : I) :=
  -∑ i, X i l * (√(μ.mass i) * R i y)

omit [Fintype V] [Fintype I] in
lemma response_rows (μ : Weights W) (R : W → V → ℝ) (f : W → I → ℝ) :
    response μ R (rows μ f) = signal μ R f := by
  funext y l
  simp only [response,signal,rows,Matrix.of_apply,Weights.mean]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (μ.nonneg _),mul_comm (f _ _)]

omit [Fintype V] [Fintype I] in
lemma response_image (μ : Weights W) (R : W → V → ℝ) (X : Matrix W I ℝ) (y : V) (l : I) :
    imageRow μ (Weighted.flip R) (functions μ X) y l = -response μ R X y l := by
  rw [response,neg_neg,imageRow,Weights.mean]
  apply sum_congr rfl
  intro i _
  change μ.mass i * (R i y * unweight μ (fun j => X j l) i) = _
  rw [mul_left_comm,unweight_mass]
  ring

omit [Fintype I] in
lemma response_matrix (μ : Weights W) (ν : Weights V) (R : W → V → ℝ) (X : Matrix W I ℝ) :
    rows ν (response μ R X) = -((encode μ ν R)ᵀ * X) := by
  ext y l
  simp only [rows,response,Matrix.of_apply,Matrix.neg_apply,Matrix.mul_apply,Matrix.transpose_apply,
    encode,mul_neg,mul_sum,neg_inj]
  exact sum_congr rfl (fun i _ => by ring)

end Subthree.Frob
