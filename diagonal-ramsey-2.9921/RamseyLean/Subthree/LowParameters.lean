import Subthree.LowPairing

/-! Set tolerances for the partition and the polar test independently of the power. -/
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

lemma low_tolerances (hh : 0 < H) (hb : 0 < B) (hk : 0 < K₁) (ht : 0 < τ) :
    ∃ M u : ℝ, 0 < M ∧ 0 < u ∧ √(K₁*M*B^4) ≤ τ/4 ∧ H^2*u ≤ τ/8 := by
  refine ⟨(τ/4)^2/(K₁*B^4),τ/8/H^2,by positivity,by positivity,?_,?_⟩
  · rw [show K₁*((τ/4)^2/(K₁*B^4))*B^4 = (τ/4)^2 by field_simp,Real.sqrt_sq (by positivity)]
  · exact (mul_div_cancel₀ _ (show H^2 ≠ 0 by positivity)).le

lemma information_scale (hh : 0 < H) (hb : 0 < B) (ha : 0 < a) (hm : 0 < M)
    (C : ℝ) : ∃ η N₀ : ℝ, 0 < η ∧ ∀ n t : ℝ, N₀ ≤ n → t ≤ η*n*(2*B)^2 →
      H^2*((log C + 2*t)/a) ≤ M*n := by
  let η := (a*M)/(4*H^2*(2*B)^2)
  refine ⟨η,(2*H^2*log C)/(a*M),by unfold η; positivity,?_⟩
  intro n t hn ht
  rw [div_le_iff₀ (by positivity)] at hn
  have he : (4*H^2)*(η*n*(2*B)^2) = a*M*n := by unfold η; field_simp
  rw [← mul_div_assoc,div_le_iff₀ ha]
  linarith only [hn,he,mul_le_mul_of_nonneg_left ht (show 0 ≤ 4*H^2 by positivity)]


end Localize

end Residual

end Subthree.Frob
