import Subthree.BandEnergy

/-! Hilbert space Cauchy–Schwarz for a simultaneous matrix family. -/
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

lemma total_action (hs : ∀ j, (A j)ᵀ = A j) (ho : Op (sumGram A) a) (Z : Matrix I K ℝ) :
    ∑ j, ‖A j*Z‖^2 ≤ a*‖Z‖^2 := by
  have he : ∑ j, ‖A j*Z‖^2 = ⟪Z,sumGram A*Z⟫ := by
    rw [sumGram,Matrix.sum_mul,inner_sum]
    apply sum_congr rfl
    intro j _
    rw [← real_inner_self_eq_norm_sq,move_left,hs,Matrix.mul_assoc]
  rw [he,real_inner_comm,sq,← mul_assoc]
  exact (inner_le _ _).trans (mul_le_mul_of_nonneg_right (ho _) (norm_nonneg _))

lemma total_right (hs : ∀ j, (A j)ᵀ = A j) (ho : Op (sumGram A) a) (Z : Matrix K I ℝ) :
    ∑ j, ‖Z*A j‖^2 ≤ a*‖Z‖^2 := by
  have he := total_action hs ho Zᵀ
  rw [Matrix.frobenius_norm_transpose] at he
  conv_lhs =>
    arg 2
    ext j
    rw [← Matrix.frobenius_norm_transpose,Matrix.transpose_mul,hs]
  exact he

lemma family_schwarz (hs : ∀ j, (A j)ᵀ = A j) (ho : Op (sumGram A) a) (ha : 0 ≤ a)
    (X Y : Matrix I I ℝ) : ⟪∑ j, A j * X * (A j)ᵀ,Y⟫ ≤ a*‖X‖*‖Y‖ := by
  rw [sum_inner]
  conv_lhs =>
    arg 2
    ext j
    rw [move_right,Matrix.transpose_transpose]
  apply (sum_le_sum fun j _ => inner_le (A j*X) (Y*A j)).trans
  apply le_of_sq_le_sq _ (by positivity)
  apply (sum_mul_sq_le_sq_mul_sq univ (fun j => ‖A j*X‖) (fun j => ‖Y*A j‖)).trans
  apply (mul_le_mul (total_action hs ho X) (total_right hs ho Y)
    (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)).trans_eq
  ring


end Residual

end Subthree.Frob
