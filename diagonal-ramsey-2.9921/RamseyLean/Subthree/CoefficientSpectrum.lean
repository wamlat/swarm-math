import Subthree.RetainedEnergy

/-! The coefficient and row selections have identical masses including any repeated eigenvalues. -/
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

variable [DecidableEq I] [DecidableEq W]

namespace Band
variable (D : Band μ x)
variable {F : Matrix I I ℝ} {t d : ℝ}

open Ent.Normal
variable {τ ε : ℝ} {v : V → Vec I} {H : W → V → ℝ}

variable {γ q K₁ : ℝ}
variable {δ B M : ℝ}

variable {ρ ξ : ℝ}

def eigen (μ : Weights W) (x : W → Vec I) := (axesOf μ x).e

lemma eigen_nonneg (μ : Weights W) (x : W → Vec I) (i : I × I) : 0 ≤ eigen μ x i :=
  (axesOf μ x).en i

lemma eigen_mass (S : Set ℝ) [DecidablePred (· ∈ S)] :
    (ofSet μ x S).mass = ∑ i with eigen μ x i ∈ S, eigen μ x i ^ 2 := by
  classical
  rw [mass,sum_filter]
  apply sum_congr rfl
  intro i _
  change ((ofSet μ x S).keep (eigen μ x i) * eigen μ x i)^2 = _
  by_cases h : eigen μ x i ∈ S <;> simp [ofSet,h]

def fixed (μ : Weights W) (x : W → Vec I) (n a b : ℝ) :=
  ofSet μ x {z | a ≤ n*z ∧ n*z ≤ b}

lemma fixed_mass (μ : Weights W) (x : W → Vec I) (n a b : ℝ) :
    (fixed μ x n a b).mass =
      ∑ i with a ≤ n*eigen μ x i ∧ n*eigen μ x i ≤ b, eigen μ x i ^ 2 := by
  classical
  unfold fixed
  rw [eigen_mass]
  congr 1

lemma slice_coefficients (μ : Weights W) (x : W → Vec I) (n t δ : ℝ) :
    (slice μ x n t δ).mass =
      ∑ i with t^2 ≤ n*eigen μ x i ∧ eigen μ x i ≤ δ, eigen μ x i ^ 2 := by
  classical
  unfold slice
  rw [eigen_mass]
  congr 1

end Band

end Residual

end Subthree.Frob
