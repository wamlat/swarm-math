import Subthree.SmallCoefficient

/-! Control the pairings with partition errors by the graph polar estimate and a quadratic inequality. -/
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

variable {m : ℕ} {L₁ : Fin m → Matrix I I ℝ} {L₂ : Fin m → Matrix J J ℝ}

variable {v v' : Fin m → W → Vec I} {e e' : Fin m → W → Vec J}

variable {y' : W → Vec J}

variable {H : ℝ} {N : Matrix W W ℝ} {Z : Matrix W I ℝ}

open Quad.Partition Observe
variable [DecidableEq W] {t : W → W} {l : ℕ}

variable {T₀ : Matrix (J × K) I ℝ}

omit [DecidableEq W] in
lemma error_inner {g : Matrix I I ℝ} (hn : 0 < n) (hg : Op g H)
    (hu : n*triple μ x y z ≤ u) (T₀ : Matrix (J × K) I ℝ) :
    ⟪T₀,regressor μ n (projectRows g x) y z⟫ ≤ ‖T₀‖^2/4 + n*(H^2*u) := by
  have he : ‖regressor μ n (projectRows g x) y z‖^2 ≤ n*(H^2*u) := by
    rw [regressor,Matrix.frobenius_norm_transpose,form_left]
    apply (pow_le_pow_left₀ (norm_nonneg _) (hg _) 2).trans
    rw [mul_pow,form_norm]
    linarith only [mul_le_mul_of_nonneg_left hu (mul_nonneg hn.le (sq_nonneg H))]
  apply (inner_le _ _).trans
  linarith only [he,sq_nonneg (‖T₀‖ - 2*‖regressor μ n (projectRows g x) y z‖)]

lemma error_tests (hp : Polar μ x l (2*B) (noiseMoments η B) B D u)
    (hl : 0 < (l:ℝ)) (he : 0 < η)
    (hy : ∀ i, ‖y i‖ ≤ B) (hz : ∀ i, ‖z i‖ ≤ B)
    (hv : Variance μ y (D/l)) (hw : Variance μ z (D/l))
    (h₁ : Directional μ (noise μ t y) (η*l)) (h₂ : Directional μ (noise μ t z) (η*l)) :
    (l:ℝ)*triple μ x (noise μ t y) z ≤ u ∧
    (l:ℝ)*triple μ x (guess μ t y) (noise μ t z) ≤ u := by
  obtain ⟨hy₁,hy₂⟩ := noise_regular h₁ hl he hy
  obtain ⟨hz₁,hz₂⟩ := noise_regular h₂ hl he hz
  rw [triple_flip μ (guess μ t y) (noise μ t z)]
  exact ⟨hp _ _ hy₁ hy₂ hz hw,
    hp _ _ hz₁ hz₂ (Quad.Partition.length μ t hy) (variance_guess hv t)⟩


end Localize

end Residual

end Subthree.Frob
