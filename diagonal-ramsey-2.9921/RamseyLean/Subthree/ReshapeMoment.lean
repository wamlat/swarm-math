import Subthree.BlockReshape

/-! Reshape a weighted tensor mean as a product of ordinary and weighted analysis matrices. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Retain
variable {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix I J ℝ} {Y : Matrix J K ℝ} {A : Matrix I J ℝ} {Z : Matrix K L ℝ}

variable {A B C₀ D₀ : Type}
  {ι κ : D₀ → Type}

def copiesOf (A : Type) [Fintype A] (x : W → Vec I) (w : W) := word fun _ : A => x w

omit [Fintype I] [Fintype J] in
lemma general_cross (μ : Weights W) (x : W → Vec I) (y : W → Vec J) (f : W → ℝ)
    (i : I) (j : J) :
    (masked μ x f * analysis μ y) i j = μ.mean (fun w => f w*(x w i () * y w j ())) := by
  rw [Matrix.mul_apply,Weights.mean]
  refine sum_congr rfl fun w _ => ?_
  simp only [masked,analysis,rows,Matrix.transpose_apply,Matrix.of_apply,Matrix.smul_apply,
    smul_eq_mul]
  rw [mul_mul_mul_comm,Real.mul_self_sqrt (μ.nonneg _),mul_assoc]

omit [Fintype I] in
lemma reshape_moment [Fintype A] [Fintype B] [Fintype C₀] (g : B ⊕ C₀ ≃ A)
    (μ : Weights W) (x : W → Vec I) (f : W → ℝ) :
    flat (glue g I) (moment μ (copiesOf A x) f) =
      masked μ (copiesOf B x) f * analysis μ (copiesOf C₀ x) := by
  ext i j
  rw [general_cross]
  simp only [flat,Matrix.of_apply,moment,meanVec,Matrix.sum_apply,Matrix.smul_apply,
    smul_eq_mul,Weights.mean]
  refine sum_congr rfl fun w _ => ?_
  unfold copiesOf
  rw [word_split g]
  simp only [box,Tensor.vec,Matrix.of_apply,Equiv.symm_apply_apply]

lemma cov_op (hp : Prior μ x n d b a C) {f : W → ℝ}
    (hm : 0 ≤ M) (hf : ∀ w, |f w| ≤ M) : Op (Quad.cov μ x f) (M*b/n) := by
  have hb := div_pos hp.cost hp.power
  rw [mul_div_assoc]
  intro _ _ Z
  refine Quad.op_by_inner (Quad.cov μ x f) (mul_nonneg hm hb.le) ?_ Z
  intro v u
  rw [Quad.cov_form]
  apply (masked_cs μ _ _ _ hf).trans
  have hu := mul_le_mul_of_nonneg_left (hp.variance u) (sq_nonneg M)
  exact (mul_le_mul hu (hp.variance v) (μ.mean_nonneg fun _ => sq_nonneg _)
    (by positivity)).trans_eq (by ring)

end Retain

end Residual

end Subthree.Frob
