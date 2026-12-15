import Subthree.TransferSupport

/-! Bound the two spectral losses by the trace before either truncation. -/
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

lemma dominated_pair (hp : X.PosSemidef) (hle : (b • P-Y).PosSemidef) :
    ⟪X,Y⟫ ≤ b * ⟪X,P⟫ := by
  simpa only [inner_sub_right,real_inner_smul_right,sub_nonneg] using positive_pair hp hle

lemma cut_pair {Z : Matrix J J ℝ} (hy : LowerCut X P Y δ b)
    (hu : LowerCut U Q Z δ τ) (ht : 0 ≤ τ) (A : K → Matrix J I ℝ) :
    ⟪transfer A Y,Z⟫ ≤ τ*b*⟪transfer A P,Q⟫ := by
  have he := dominated_pair (transfer_positive (fun k => (A k)ᵀ) hu.proj.pos) hy.upper
  change ⟪pull A Q,Y⟫ ≤ b * ⟪pull A Q,P⟫ at he
  rw [real_inner_comm Y (pull A Q),real_inner_comm P (pull A Q),← transfer_pair,← transfer_pair] at he
  rw [mul_assoc]
  exact (dominated_pair (transfer_positive A hy.pos) hu.upper).trans
    (mul_le_mul_of_nonneg_left he ht)

lemma SplitBounds.loss {Z : Matrix J J ℝ} (h : SplitBounds A n D K₁)
    (hp : U.PosSemidef) (hy : LowerCut (pull A U) P Y δ b)
    (hu : LowerCut U Q Z δ τ) (ht : 0 ≤ τ) (hd : 0 ≤ δ) :
    ‖pull A U‖^2 ≤ δ*(1+K₁^2)*(pull A U).trace + τ*b*⟪transfer A P,Q⟫ := by
  have hv : (pull A U).PosSemidef := transfer_positive _ hp
  have h₁ := positive_dual hv hy.tail
  rw [inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm,← transfer_pair] at h₁
  have h₂ := positive_dual (transfer_positive A hy.pos) hu.tail
  rw [inner_sub_right] at h₂
  have h₃ := (transfer_trace A hy.pos h.right).trans
    (mul_le_mul_of_nonneg_left (trace_le hy.below) (sq_nonneg _))
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left h₃ hd,cut_pair hy hu ht A]


end Localize

end Residual

end Subthree.Frob
