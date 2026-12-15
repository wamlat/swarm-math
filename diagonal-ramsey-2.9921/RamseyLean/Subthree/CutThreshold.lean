import Subthree.SmallRange

/-! Specify a fixed threshold retaining half of the lower bound for the pairing. -/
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

def threshold (ξ K₁ r : ℝ) := ξ/2/((1+K₁^2)*K₁^2*r)

def signal (ξ K₁ τ : ℝ) := ξ/2/(τ*(τ*K₁^2))

def allowance (ξ K₁ r : ℝ) := ((1+K₁^2)*r)/threshold ξ K₁ r

lemma threshold_pos (hξ : 0 < ξ) (hk : 0 < K₁) (hr : 0 < r) :
    0 < threshold ξ K₁ r := by unfold threshold; positivity

lemma signal_pos (hξ : 0 < ξ) (hk : 0 < K₁) (ht : 0 < τ) :
    0 < signal ξ K₁ τ := by unfold signal; positivity

lemma allowance_pos (hξ : 0 < ξ) (hk : 0 < K₁) (hr : 0 < r) :
    0 < allowance ξ K₁ r := by unfold allowance threshold; positivity

lemma SplitBounds.retained {Z : Matrix J J ℝ} (h : SplitBounds A n D K₁)
    (hu : Selected μ w y A U n τ r ξ) (hξ : 0 < ξ) (ht : 0 < τ) (hr : 0 < r)
    (hp : LowerCut (pull A U) P Y (threshold ξ K₁ r) (τ*K₁^2))
    (hq : LowerCut U Q Z (threshold ξ K₁ r) τ) :
    n*signal ξ K₁ τ < ⟪transfer A P,Q⟫ := by
  have hk := h.pos
  have hd := threshold_pos hξ hk hr
  have hle := hu.gain.trans_le (h.loss hu.pos hp hq ht.le hd.le)
  have he : threshold ξ K₁ r*(1+K₁^2)*(pull A U).trace ≤ n*(ξ/2) := by
    apply (mul_le_mul_of_nonneg_left ((h.pull_trace hu.pos).trans
      (mul_le_mul_of_nonneg_left hu.tr (sq_nonneg _))) (show 0 ≤ threshold ξ K₁ r*(1+K₁^2)
        by positivity)).trans_eq
    unfold threshold
    field_simp
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ τ*(τ*K₁^2) by positivity)
  rw [show τ*(τ*K₁^2)*(n*signal ξ K₁ τ) = n*(ξ/2) by unfold signal; field_simp]
  linarith only [hle,he]


end Localize

end Residual

end Subthree.Frob
