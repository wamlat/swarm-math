import Subthree.SpectralSlice

/-! A spectral cap bounds the restricted operator and a positive lower endpoint controls the projection. -/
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

variable [DecidableEq I] [DecidableEq J] {A₀ : Matrix J I ℝ}
  (s₁ : Spectrum A₀ 1) {S₁ : Set ℝ}
open scoped Classical

lemma slice_op (hb : 0 ≤ b) (hs : ∀ a ∈ S₁, a ≤ b) :
    Op (A₀*sliceProj s₁ S₁) (√b) := by
  apply Op.of_gram hb
  rw [slice_gram]
  apply s₁.q.operator hb
  intro i
  unfold selectBit
  split
  · next hi => rw [one_mul,abs_of_nonneg (s₁.en i)]; exact hs _ hi
  rw [zero_mul,abs_zero]
  exact hb

lemma slice_order (hs : ∀ a ∈ S₁, b ≤ a) :
    (A₀ᵀ*A₀-b • sliceProj s₁ S₁).PosSemidef := by
  have hc := s₁.col
  rw [one_smul] at hc
  rw [← hc,sliceProj,← s₁.q.smul,← s₁.q.sub]
  apply axes_positive
  intro i
  unfold selectBit
  split
  · next hi => rw [mul_one]; exact sub_nonneg.mpr (hs _ hi)
  rw [mul_zero,sub_zero]
  exact s₁.en i

lemma slice_support (hp : IsProj P) (ha : A₀ * P = A₀)
    (hb : 0 < b) (hs : ∀ a ∈ S₁, b ≤ a) :
    P*sliceProj s₁ S₁ = sliceProj s₁ S₁ := by
  have he := congrArg Matrix.transpose ha
  rw [Matrix.transpose_mul,hp.symm] at he
  have hu := positive_support hp ((slice_projection s₁ S₁).pos.smul hb.le)
    (slice_order s₁ hs) (by rw [← Matrix.mul_assoc,he])
  rw [Matrix.mul_smul] at hu
  exact smul_right_injective _ hb.ne' hu


end Localize

end Residual

end Subthree.Frob
