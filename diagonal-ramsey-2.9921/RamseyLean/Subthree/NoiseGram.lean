import Subthree.JointPrediction

/-! The same conditional error has bounded scaled fourth and eighth Gram moments. -/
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

def noiseBound (η B : ℝ) (p : ℕ) := (Quad.Partition.factor * p * (2*B)^2 / η)^p

omit [DecidableEq W] in
lemma noiseBound_nn (he : 0 < η) (B : ℝ) (p : ℕ) : 0 ≤ noiseBound η B p := by
  have hh := Quad.Partition.factor_pos
  unfold noiseBound
  positivity

omit [DecidableEq W] in
lemma directional_gram (h : Directional μ x (η*n)) (hn : 0 < n) (he : 0 < η)
    (hx : ∀ i, ‖x i‖ ≤ 2*B) (p : ℕ) :
    n^p * gramMoment μ x (2*p) ≤ noiseBound η B p := by
  have hh := Quad.Partition.factor_pos
  rw [gramMoment,Weights.avg_columns,← Weights.mean_scale]
  apply μ.mean_le
  intro j
  apply (mul_le_mul_of_nonneg_left (h (x j) p) (pow_nonneg hn.le _)).trans
  rw [← mul_pow]
  unfold noiseBound
  apply pow_le_pow_left₀ (by positivity)
  rw [show n*(Quad.Partition.factor * p * ‖x j‖^2/(η*n)) =
    Quad.Partition.factor * p * ‖x j‖^2/η by field_simp]
  gcongr
  exact hx j

end Localize

end Residual

end Subthree.Frob
