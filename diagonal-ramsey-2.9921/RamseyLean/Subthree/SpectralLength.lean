import Subthree.PolarizedTest

/-! A high covariance projection has bounded mean squared length from the second Gram moment alone. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

variable {F : Matrix I I ℝ} {G : Matrix J J ℝ}

open Padded (slot)
variable {k l : ℕ}

variable [DecidableEq I] [DecidableEq W] (s₁ : Spectrum (analysis μ x)ᵀ 1)

lemma high_length (b : ℝ) :
    b * μ.mean (fun i => ‖s₁.E b*x i‖^2) ≤ gramMoment μ x 2 := by
  let A := (analysis μ x)ᵀ
  have hr := s₁.row
  rw [one_smul] at hr
  have h₁ : μ.mean (fun i => ‖s₁.E b*x i‖^2) = ⟪s₁.E b,A*Aᵀ⟫ := by
    rw [← analysis_norm,analysis_map,← Matrix.frobenius_norm_transpose,Matrix.transpose_mul,
      Matrix.transpose_transpose,← real_inner_self_eq_norm_sq,move_left,← Matrix.mul_assoc,
      (s₁.isProj b).gram,real_inner_comm,move_right]
  have h₂ : gramMoment μ x 2 = ‖A*Aᵀ‖^2 := by
    unfold A
    rw [Matrix.transpose_transpose,← gram_norm,analysis_left,← real_inner_self_eq_norm_sq,
      encode_inner,← Weights.avg_rows]
    simp only [gramMoment,sq]
  rw [h₁,h₂]
  unfold A
  rw [← hr,Spectrum.E,axes_pair,s₁.p.norm_sq,mul_sum]
  apply sum_le_sum
  intro i _
  unfold sharp
  split
  · next h => rw [one_mul,sq]; exact mul_le_mul_of_nonneg_right h.le (s₁.dn i)
  · rw [zero_mul,mul_zero]
    exact sq_nonneg _


end Localize

end Residual

end Subthree.Frob
