import Subthree.RunFixedAlternative

/-! The projection off the large coefficient eigenvectors leaves exactly the lower spectral tail. -/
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

def low (μ : Weights W) (x : W → Vec I) (δ : ℝ) :=
  (axesOf μ x).q.mat (fun l => if eigen μ x l ≤ δ then 1 else 0)

lemma low_proj : IsProj (low μ x δ) := by
  refine ⟨Axes.symm _ _,?_⟩
  rw [low,← Axes.mul]
  congr 1
  funext i
  split <;> simp

def secondMoment (μ : Weights W) (x : W → Vec I) :=
  (Quad.features μ x x)ᵀ * Quad.features μ x x

lemma low_covariance :
    low μ x δ * secondMoment μ x * (low μ x δ)ᵀ = tailMatrix μ x δ := by
  have hh : (axesOf μ x).q.mat (eigen μ x) = secondMoment μ x := by
    rw [eigen,(axesOf μ x).col,one_smul,secondMoment]
  rw [low_proj.symm,← hh,low,← Axes.mul,← Axes.mul,tailMatrix]
  congr 1
  funext i
  split <;> simp

lemma low_loss (hd : 0 < δ) :
    δ^2*((1 : Matrix (I × I) (I × I) ℝ) - low μ x δ).trace ≤ gramMoment μ x 4 := by
  have hh : ∑ i, eigen μ x i ^ 2 = gramMoment μ x 4 := by
    rw [← (axesOf μ x).q.norm_sq,eigen,(axesOf μ x).col,one_smul,lift_moment]
    rfl
  rw [← hh,low,← (axesOf μ x).q.one,← Axes.sub,Axes.trace,mul_sum]
  apply sum_le_sum
  intro i _
  split
  · rw [sub_self,mul_zero]
    exact sq_nonneg _
  · next he =>
      rw [sub_zero,mul_one]
      exact pow_le_pow_left₀ hd.le (le_of_not_ge he) _

end Band

end Residual

end Subthree.Frob
