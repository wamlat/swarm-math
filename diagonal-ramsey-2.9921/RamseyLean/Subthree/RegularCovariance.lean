import Subthree.TiltBounds

/-! A fourth-moment bound for the row Gram kernel forces small covariance without any directional tail hypothesis. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

structure Fit (μ : Weights W) (x : W → Vec I) (n A B : ℝ) : Prop where
  power : 0 < n
  length : ∀ i, ‖x i‖ ≤ A
  fourth : n^2 * μ.avg (fun i j => ⟪x i,x j⟫^4) ≤ B

def momentMatrix (μ : Weights W) (x : W → Vec I) := cov μ x (fun _ => 1)

lemma moment_norm (μ : Weights W) (x : W → Vec I) :
    ‖momentMatrix μ x‖^2 = μ.avg (fun i j => ⟪x i,x j⟫^2) := by
  rw [← real_inner_self_eq_norm_sq,Weights.avg_rows]
  simp only [momentMatrix,cov,one_smul,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,dyad_inner,pow_two,Weights.mean,mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [real_inner_comm (x i)]

lemma Fit.moment (h : Fit μ x n A B) :
    ‖momentMatrix μ x‖^4 ≤ B/n^2 := by
  apply le_trans _ ((le_div_iff₀ (sq_pos_of_pos h.power)).mpr ((mul_comm _ _).trans_le h.fourth))
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,moment_norm,Weights.avg_rows,Weights.avg_rows]
  refine (Observe.mean_power μ (fun i => μ.mean_nonneg fun j => sq_nonneg ⟪x i,x j⟫) 2).trans ?_
  exact μ.mean_mono fun i => by
    simpa only [← pow_mul] using Observe.mean_power μ (fun j => sq_nonneg ⟪x i,x j⟫) 2

lemma action_mean (μ : Weights W) (x : W → Vec I) (M : Matrix I I ℝ) :
    μ.mean (fun i => ‖M * x i‖^2) ≤ ‖M‖^2 * ‖momentMatrix μ x‖ := by
  have he (i : W) : ⟪Mᵀ*M,x i * (x i)ᵀ⟫ = ‖M*x i‖^2 := by
    rw [real_inner_comm,move_right,Matrix.transpose_transpose,Matrix.mul_assoc,← move_left,
      real_inner_self_eq_norm_sq]
  have hu : ⟪Mᵀ*M,momentMatrix μ x⟫ = μ.mean (fun i => ‖M*x i‖^2) := by
    simp only [momentMatrix,cov,one_smul,inner_sum,real_inner_smul_right,he,Weights.mean]
  rw [← hu]
  apply (inner_le _ _).trans
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [pow_two]
  simpa using op_of_frob Mᵀ M

end Quad
end Subthree.Frob
