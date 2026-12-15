import Subthree.ScaledEnergy

/-! List the action of a matrix family on a fixed vector and identify its total energy. -/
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

variable {A : J → Matrix I I ℝ} {F : Matrix I I ℝ}

def applyAll (A : J → Matrix I K ℝ) (z : Vec K) : Matrix I J ℝ :=
  Matrix.of fun i j => (A j * z) i ()

lemma action_norm (A : J → Matrix I K ℝ) (z : Vec K) :
    ‖applyAll A z‖^2 = ∑ j, ‖A j*z‖^2 := by
  rw [norm_square,sum_comm]
  simp only [squares,applyAll,Matrix.of_apply]

lemma action_energy (hs : ∀ j, (A j)ᵀ = A j) (z : Vec I) :
    ‖applyAll A z‖^2 = ⟪z,sumGram A*z⟫ := by
  rw [action_norm,sumGram,Matrix.sum_mul,inner_sum]
  apply sum_congr rfl
  intro j _
  rw [← real_inner_self_eq_norm_sq,move_left,hs,Matrix.mul_assoc]

lemma action_bound (hs : ∀ j, (A j)ᵀ = A j) (ho : Op (sumGram A) a) (z : Vec I) :
    ‖applyAll A z‖^2 ≤ a * ‖z‖^2 := by
  rw [action_energy hs,real_inner_comm,sq,← mul_assoc]
  exact (inner_le _ _).trans (mul_le_mul_of_nonneg_right (ho _) (norm_nonneg _))

lemma trace_action (A : J → Matrix I K ℝ) (z : Vec K) :
    (applyAll A z * (applyAll A z)ᵀ).trace = ‖applyAll A z‖^2 := by
  rw [Matrix.trace_mul_comm,gram_columns]

lemma form_action (A : J → Matrix I K ℝ) (x : Vec I) (z : Vec K) :
    ⟪x,applyAll A z * (applyAll A z)ᵀ * x⟫ = ∑ j, ⟪x,A j*z⟫^2 := by
  rw [Matrix.mul_assoc]
  have he := move_left (applyAll A z)ᵀ x ((applyAll A z)ᵀ*x)
  rw [Matrix.transpose_transpose,real_inner_self_eq_norm_sq,squares] at he
  rw [← he]
  apply sum_congr rfl
  intro j _
  simp only [entries,Matrix.mul_apply,applyAll,Matrix.of_apply,Matrix.transpose_apply,
    mul_comm (x _ ())]


end Residual

end Subthree.Frob
