import Subthree.MaximalAxes

/-! The projection off a maximal family has small lost trace and a uniform directional bound. -/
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

variable [DecidableEq I] {P Q : Matrix I I ℝ}

def complement (u₁ : J → Vec I) := (1 : Matrix I I ℝ) - columns u₁ * (columns u₁)ᵀ

lemma fixed (hu : Axial u₁) {v : Vec I} (hv : complement u₁ * v = v) (j : J) :
    ⟪u₁ j,v⟫ = 0 := by
  classical
  have he : (columns u₁)ᵀ * complement u₁ = 0 := by
    rw [complement,Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,hu.gram,
      Matrix.one_mul,sub_self]
  have hh : (columns u₁)ᵀ * v = 0 := by
    rw [← hv,← Matrix.mul_assoc,he,Matrix.zero_mul]
  rw [entries]
  exact congrArg (fun M : Vec J => M j ()) hh

structure Good (μ : Weights W) (x : W → Vec I) (n ε δ : ℝ) (P : Matrix I I ℝ) : Prop where
  projection : IsProj P
  loss : ((1 : Matrix I I ℝ) - P).trace ≤ δ*n^2
  bound : ∀ v : Vec I, ‖v‖ = 1 → P*v = v → n*μ.mean (hit x ε v) < ε

theorem good_space (hs : Scarce μ x n ε δ) : ∃ P, Good μ x n ε δ P := by
  obtain ⟨J,e,u₁,hu,hh,hv⟩ := maximal_axes hs
  refine ⟨complement u₁,hu.projection.compl,?_,fun v h₁ h₂ => hv v h₁ (fixed hu h₂)⟩
  rw [complement,sub_sub_cancel,hu.trace]
  exact hh

end Flat

end Residual

end Subthree.Frob
