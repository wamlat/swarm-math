import Subthree.ProjectionRows

/-! Second moment estimates on columns pull back through any matrix contraction. -/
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

def Variance (μ : Weights W) (x : W → Vec I) (b : ℝ) :=
  ∀ v, μ.mean (fun i => ⟪x i,v⟫^2) ≤ b*‖v‖^2

lemma Variance.mono (h : Variance μ x a) (hab : a ≤ b) : Variance μ x b :=
  fun v => (h v).trans (mul_le_mul_of_nonneg_right hab (sq_nonneg _))

lemma Variance.compose (h : Variance μ x b) (hb : 0 ≤ b) {M : Matrix J I ℝ}
    (ho : Op M 1) : Variance μ (fun i => M*x i) b := by
  intro v
  simp only [move_left]
  apply (h (Mᵀ*v)).trans
  apply mul_le_mul_of_nonneg_left _ hb
  exact pow_le_pow_left₀ (norm_nonneg _) (by simpa only [one_mul] using ho.transpose zero_le_one v) _

lemma Variance.measure (h : Variance μ x b) (M : Matrix J I ℝ) :
    μ.mean (fun i => ‖M*x i‖^2) ≤ b*‖M‖^2 := by
  simp only [squares,Labels.mean_fin]
  rw [norm_square,mul_sum]
  apply sum_le_sum
  intro a _
  have hv := h (Tensor.vec (M a))
  simpa only [entries,squares,Tensor.vec,Matrix.mul_apply,Matrix.of_apply,
    mul_comm (M a _) (x _ _ ())] using hv

lemma Variance.columns (h : Variance μ x b) (M : Matrix I J ℝ) :
    μ.mean (fun i => ‖Mᵀ*x i‖^2) ≤ b*‖M‖^2 :=
  (h.measure Mᵀ).trans_eq (by rw [Matrix.frobenius_norm_transpose])


end Residual

end Subthree.Frob
