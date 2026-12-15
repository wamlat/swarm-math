import Subthree.PrimitiveBessel

/-! Weighted tensor averages. Two independent row draws give the
exact squared norm, including for signed weights. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
namespace Tensor

open Overlaps
variable {W V : Type} [Fintype W] [Fintype V]
  (μ : Weights W) (T : W → Vec I)

def meanVec : Vec I := ∑ i, μ.mass i • T i

def moment (f : W → ℝ) : Vec I := meanVec μ fun i => f i • T i

def kernel (i j : W) := ⟪T i,T j⟫

lemma mean_test (z : Vec I) :
    ⟪z,meanVec μ T⟫ = μ.mean (fun i => ⟪z,T i⟫) := by
  simp only [meanVec,inner_sum,real_inner_smul_right,Weights.mean]

lemma mean_square :
    ‖meanVec μ T‖^2 = μ.avg (kernel T) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [meanVec,sum_inner,inner_sum,real_inner_smul_left,real_inner_smul_right,
    Weights.avg,kernel,mul_assoc]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [real_inner_comm (T j)]

lemma moment_test (z : Vec I) (f : W → ℝ) :
    ⟪z,moment μ T f⟫ = μ.mean (fun i => f i * ⟪z,T i⟫) := by
  simp only [moment,mean_test,real_inner_smul_right]

lemma moment_square (f : W → ℝ) :
    ‖moment μ T f‖^2 = μ.avg (fun i j => f i * f j * kernel T i j) := by
  simp only [moment,mean_square,Weights.avg,kernel,real_inner_smul_left,real_inner_smul_right,mul_assoc]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [mul_left_comm (f j) (f i)]

lemma moment_bound (f : W → ℝ) {b : ℝ} (hf : ∀ i, |f i| ≤ b) :
    ‖moment μ T f‖^2 ≤ b^2 * μ.avg (fun i j => |kernel T i j|) := by
  rw [moment_square,← Weights.avg_scale]
  apply μ.avg_mono
  intro i j
  apply (le_abs_self _).trans
  rw [abs_mul,abs_mul,pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (hf i) (hf j) (abs_nonneg _) ((abs_nonneg _).trans (hf i))) (abs_nonneg _)

end Tensor
end Subthree.Frob
