import Subthree.PolarError

/-! Bound an entire lower spectral projection using two error pairings and one predicted pairing. -/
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

variable {g : Matrix I I ℝ}

lemma lower_pairing (hp : Polar μ x l (2*B) (noiseMoments η B) B D u)
    (hl : 0 < (l:ℝ)) (he : 0 < η) (hb : 0 < B) (hk : 0 < K₁)
    (hg : Op g H) (hy : ∀ i, ‖y i‖ ≤ B) (hz : ∀ i, ‖z i‖ ≤ B)
    (hv : Variance μ y (D/l)) (hw : Variance μ z (D/l))
    (ho : Op T₀ (√(K₁/l)))
    (hr : ⟪T₀,regressor μ l (projectRows g x) y z⟫ = ‖T₀‖^2)
    (hm : ∀ t, info μ t ≤ η*l*(2*B)^2 →
      μ.mean (fun i => ‖guess μ t (projectRows g x) i‖^2) ≤ M*l)
    (ht : √(K₁*M*B^4) ≤ τ/4) (hu : H^2*u ≤ τ/8) :
    ‖T₀‖^2 ≤ (l:ℝ)*τ := by
  obtain ⟨t,hc,h₁,h₂⟩ := simultaneous_prediction μ hy hz hb (mul_pos he hl)
  obtain ⟨e₁,e₂⟩ := error_tests hp hl he hy hz hv hw h₁ h₂
  have hm' := coefficient_estimate ho hk hl (hm t hc)
    (Quad.Partition.length μ t hy) (Quad.Partition.length μ t hz)
  rw [show K₁/l*(M*l) = K₁*M by field_simp] at hm'
  rw [regression_split μ _ _ _ _ t] at hr
  linarith only [hr,hm',error_inner hl hg e₁ T₀,error_inner hl hg e₂ T₀,
    mul_le_mul_of_nonneg_left ht hl.le,mul_le_mul_of_nonneg_left hu hl.le]


end Localize

end Residual

end Subthree.Frob
