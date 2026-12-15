import Subthree.OneFixedInput

/-! Exchange the two inputs of the central form to cover the reflected case. -/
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
  {U H : Type} [Fintype U] [Fintype H]

namespace Fork
open Coupling Slots
open Quad (kron flatten kron_op)
open scoped Classical
variable {P Q R₀ S₀ : Type} [Fintype P] [Fintype Q] [Fintype R₀] [Fintype S₀]

lemma swap_norm (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (M : Matrix J P ℝ) (N : Matrix K Q ℝ) :
    ‖form μ n x y z * kron M N‖ = ‖form μ n x z y * kron N M‖ := by
  rw [form_post,form_post,← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),form_norm,
    form_norm,triple_flip]

lemma norm_fixed_left (μ : Weights W) (n : ℝ) (x : W → Vec I) (y : W → Vec J)
    (z : W → Vec K) (v : Vec J) (M : Matrix K Q ℝ) (h : Fintype.card P = 1) :
    ‖form μ n x y z * kron (repeatCol P v) M‖ = ‖sectionMat μ n y x z v * M‖ := by
  rw [swap_norm,norm_fixed _ _ _ _ _ _ _ h]

end Fork

end Localize

end Residual

end Subthree.Frob
