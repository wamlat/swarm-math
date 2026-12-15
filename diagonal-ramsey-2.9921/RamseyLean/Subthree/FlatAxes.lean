import Subthree.RunTightness

/-! Orthonormal axes and projection onto their span, including the empty family. -/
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

namespace Flat
open Labels
variable {u₁ : J → Vec I} {m k : ℕ} {q ε δ d B : ℝ}

structure Axial (u₁ : J → Vec I) : Prop where
  unit : ∀ j, ‖u₁ j‖ = 1
  perp : ∀ j k, j ≠ k → ⟪u₁ j,u₁ k⟫ = 0

namespace Axial
variable (hu : Axial u₁)
include hu

omit [Fintype J] in
lemma restrict [DecidableEq J] (S : Finset J) : Axial (fun j : S => u₁ j) :=
  ⟨fun j => hu.unit j,fun j k h => hu.perp j k (fun e => h (Subtype.ext e))⟩

omit [Fintype J] in
lemma gram [DecidableEq J] : (columns u₁)ᵀ * columns u₁ = 1 := by
  rw [columns_gram]
  ext j k
  rw [Matrix.of_apply,kernel,Matrix.one_apply]
  split
  · next h => rw [h,real_inner_self_eq_norm_sq,hu.unit,one_pow]
  exact hu.perp _ _ (by assumption)

lemma isometry : Op (columns u₁) 1 := by
  classical
  intro K _ X
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← real_inner_self_eq_norm_sq,move_left,← Matrix.mul_assoc,hu.gram,
    Matrix.one_mul,real_inner_self_eq_norm_sq]

lemma projection : IsProj (columns u₁ * (columns u₁)ᵀ) := by
  classical
  refine ⟨by rw [Matrix.transpose_mul,Matrix.transpose_transpose],?_⟩
  rw [Matrix.mul_assoc,← Matrix.mul_assoc (columns u₁)ᵀ,hu.gram,Matrix.one_mul]

lemma trace : (columns u₁ * (columns u₁)ᵀ).trace = (Fintype.card J : ℝ) := by
  classical
  rw [Matrix.trace_mul_comm,hu.gram,Matrix.trace_one]

end Axial

end Flat

end Residual

end Subthree.Frob
