import Subthree.SpectralLength

/-! Pair Gram kernels via the rectangular matrix of cross moments and control the discarded low spectrum. -/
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

def kernelPair (μ : Weights W) (x : W → Vec I) (y : W → Vec J) :=
  μ.avg fun i j => kernel x i j * kernel y i j

lemma kernelPair_eq (μ : Weights W) (x : W → Vec I) (y : W → Vec J) :
    kernelPair μ x y = ‖(analysis μ x)ᵀ * analysis μ y‖^2 := by
  have he := cross (analysis μ x)ᵀ (analysis μ y)ᵀ
  rw [Matrix.transpose_transpose,Matrix.transpose_transpose,analysis_left,analysis_left,
    encode_inner,← Weights.avg_rows] at he
  exact he.symm

lemma kernelPair_nonneg (μ : Weights W) (x : W → Vec I) (y : W → Vec J) :
    0 ≤ kernelPair μ x y := by rw [kernelPair_eq]; exact sq_nonneg _

lemma pair_split [DecidableEq I] (hp : IsProj P) (μ : Weights W) (x : W → Vec I)
    (y : W → Vec J) :
    kernelPair μ x y = kernelPair μ (projectRows P x) y + kernelPair μ (projectRows (1-P) x) y := by
  rw [kernelPair,kernelPair,kernelPair,← Weights.avg_add]
  exact congrArg μ.avg (funext fun i => funext fun j => by rw [kernel_split hp x,add_mul])

lemma pair_low [DecidableEq I] [DecidableEq W] (s : Spectrum (analysis μ x)ᵀ 1)
    (hb : 0 < b) (hy : ∀ i, ‖y i‖ ≤ C) :
    kernelPair μ (leftover s b) y ≤ b*C^2 := by
  rw [kernelPair_eq]
  unfold leftover projectRows
  rw [analysis_map,Matrix.transpose_mul,Matrix.transpose_transpose]
  have ho := s.E_compl zero_lt_one hb (analysis μ y)
  apply (pow_le_pow_left₀ (norm_nonneg _) ho 2).trans
  rw [div_one,mul_pow,Real.sq_sqrt hb.le,analysis_norm]
  exact mul_le_mul_of_nonneg_left (μ.mean_le fun i =>
    pow_le_pow_left₀ (norm_nonneg _) (hy i) 2) hb.le


end Localize

end Residual

end Subthree.Frob
