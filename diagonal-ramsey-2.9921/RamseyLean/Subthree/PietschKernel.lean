import Subthree.PietschRestricted

/-! Reweight the kernel while retaining its action, operator bound and Hilbert–Schmidt bound. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Pietsch
open _root_.Matrix
variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]
  {ν : Weights V} {μ σ : Weights W} {L : W → V → ℝ}
  {K B C D R t : ℝ} {z : V → Vec I} {x u : Vec I} {Z : Matrix I I ℝ}

variable {γ : Weights V}

def kernel (ν γ : Weights V) (L : W → V → ℝ) (i : W) (y : V) :=
  (ν.mass y/γ.mass y)*L i y

namespace Control
variable (H : Control σ ν γ L B)
include H

lemma weight (y : V) : ν.mass y / γ.mass y ≤ 2 := by
  rcases (γ.nonneg y).eq_or_lt with hy|hy
  · simp [← hy]
  exact (div_le_iff₀ hy).mpr (H.half y)

lemma action (f : V → ℝ) :
    Ent.action γ (kernel ν γ L) f = Ent.action ν L f := by
  funext i
  apply sum_congr rfl
  intro y _
  have h : γ.mass y * (ν.mass y / γ.mass y) = ν.mass y := by
    rcases (γ.nonneg y).eq_or_lt with hy|hy
    · have hv := H.half y
      rw [← hy,mul_zero] at hv
      simp [← hy,le_antisymm hv (ν.nonneg y)]
    exact mul_div_cancel₀ _ hy.ne'
  change γ.mass y * ((ν.mass y / γ.mass y * L i y)*f y) = ν.mass y * (L i y*f y)
  rw [← mul_assoc,← mul_assoc,h,mul_assoc]

lemma op : Op (encode σ γ (kernel ν γ L)) B := by
  have ho : Weighted.Op σ γ (kernel ν γ L) (B^2) := by
    intro f
    rw [H.action]
    exact H.test f
  have ha : Op (encode σ γ (kernel ν γ L)) (√(B^2)) := encode_op ho (sq_nonneg _)
  rw [Real.sqrt_sq H.pos.le] at ha
  exact @ha

lemma entry (hb : 0 ≤ K) (h : ∀ i y, |L i y| ≤ K) (i : W) (y : V) :
    |kernel ν γ L i y| ≤ 2*K := by
  rw [kernel,abs_mul,abs_of_nonneg (div_nonneg (ν.nonneg _) (γ.nonneg _))]
  exact (mul_le_mul_of_nonneg_left (h i y) (div_nonneg (ν.nonneg _) (γ.nonneg _))).trans
    (mul_le_mul_of_nonneg_right (H.weight y) hb)

lemma hs (hb : 0 ≤ K) (h : ∀ i y, |L i y| ≤ K) :
    ‖encode σ γ (kernel ν γ L)‖ ≤ 2*K := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [encode_norm]
  exact σ.mean_le fun i => γ.mean_le fun y =>
    sq_le_sq.mpr ((H.entry hb h i y).trans (le_abs_self _))

end Control


end Pietsch

end Subthree
