import Subthree.CutThreshold

/-! Produce the two support projections for a single selected row. -/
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

structure Confined (A : K → Matrix J I ℝ) (F : Matrix I I ℝ) (G : Matrix J J ℝ) : Prop where
  left : IsProj F
  right : IsProj G
  input : ∀ k, F*(A k)ᵀ = (A k)ᵀ
  output : ∀ k, G*A k = A k

def Wins (μ : Weights W) (x : W → Vec I) (y : W → Vec J) (A : K → Matrix J I ℝ)
    (F : Matrix I I ℝ) (G : Matrix J J ℝ) (n C η : ℝ) :=
  ∃ P Q, SmallRange μ x F P n C ∧ SmallRange μ y G Q n C ∧ n*η < ⟪transfer A P,Q⟫

theorem SplitBounds.two_supports (h : SplitBounds A n D K₁) (hf : Confined A F G)
    (hn : 0 < n) (hu : Selected μ w y A U n τ r ξ)
    (hξ : 0 < ξ) (ht : 0 < τ) (hr : 0 < r) :
    Wins μ w y A F G n (allowance ξ K₁ r) (signal ξ K₁ τ) := by
  have hk := h.pos
  have hd := threshold_pos hξ hk hr
  have hv : (pull A U).PosSemidef := transfer_positive _ hu.pos
  obtain ⟨P,Y,hp⟩ := lower_cut hv (h.pull_op hu.pos hu.op ht.le) (by positivity) hd
  obtain ⟨Q,Z,hq⟩ := lower_cut hu.pos hu.op ht.le hd
  have hu₁ : U.trace ≤ (1+K₁^2)*r*n := by
    apply hu.tr.trans
    apply mul_le_mul_of_nonneg_right _ hn.le
    nlinarith only [mul_nonneg (sq_nonneg K₁) hr.le]
  have hv₁ : (pull A U).trace ≤ (1+K₁^2)*r*n := by
    apply (h.pull_trace hu.pos).trans
    rw [mul_assoc]
    exact mul_le_mul (le_add_of_nonneg_left zero_le_one) hu.tr hu.pos.trace_nonneg (by positivity)
  have hc : cost μ y U + cost μ w (pull A U) ≤ ((1+K₁^2)*r)^2 := by
    apply hu.costs.trans
    apply pow_le_pow_left₀ hr.le _ 2
    nlinarith only [mul_nonneg (sq_nonneg K₁) hr.le]
  refine ⟨P,Q,hp.small hd hf.left (transfer_support hf.input U) hv₁ ?_,
    hq.small hd hf.right (hu.supported hf.right hf.output) hu₁ ?_,h.retained hu hξ ht hr hp hq⟩
  · exact (le_add_of_nonneg_left (cost_nonneg _ _ _)).trans hc
  · exact (le_add_of_nonneg_right (cost_nonneg _ _ _)).trans hc


end Localize

end Residual

end Subthree.Frob
