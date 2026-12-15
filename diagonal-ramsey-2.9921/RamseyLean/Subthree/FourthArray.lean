import Subthree.CycleSignal

/-! Store the fourth moment as a matrix with one distinguished coordinate. -/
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


variable {H : ℝ} {F : Matrix I I ℝ} {G : Matrix J J ℝ}
namespace Middle
open Quad (kron kron_transpose)
variable {A : Matrix (I × J) K ℝ} {R₀ S₀ : Matrix K K ℝ}
  {P' : Matrix I I ℝ} {Q' : Matrix J J ℝ}
  {h κ σ ζ : ℝ} {t : Finset L} {k m : ℕ}

open Quad (flatten vectorize)
variable {U : Matrix (I × J) K ℝ} {v : Vec J} {u : Vec I}

def array (μ : Weights W) (z : W → Vec K) :=
  (analysis μ (fun i => cube (z i)))ᵀ * analysis μ z

lemma array_norm (μ : Weights W) (z : W → Vec K) :
    ‖array μ z‖^2 = gramMoment μ z 4 := by
  have hh := cross (analysis μ (fun i => cube (z i)))ᵀ (analysis μ z)ᵀ
  rw [Matrix.transpose_transpose,Matrix.transpose_transpose,
    analysis_left,analysis_left,encode_inner,← Weights.avg_rows] at hh
  apply hh.trans
  apply congrArg μ.avg
  funext i j
  simp only [kernel,cube,prodVec,box_inner]
  ring

lemma array_test (μ : Weights W) (z : W → Vec K)
    (D : Matrix ((K × K) × K) K ℝ) :
    μ.mean (fun i => ⟪D*z i,cube (z i)⟫) = ⟪D,array μ z⟫ := by
  rw [mean_inner,analysis_map,move_left,← inner_transpose,Matrix.transpose_mul,
    Matrix.transpose_transpose,Matrix.transpose_transpose]
  rfl

lemma array_projection (hs : IsProj S₀) (hu : U*S₀ = U) :
    μ.mean (fun i => ⟪cycle U*z i,cube (z i)⟫) ≤ ‖cycle U‖*‖array μ z*S₀‖ := by
  have he : cycle U*S₀ = cycle U := by rw [cycle,Matrix.mul_assoc,hu]
  rw [array_test]
  conv_lhs => rw [← he,move_right,hs.symm]
  exact inner_le _ _


end Middle

end Localize

end Residual

end Subthree.Frob
