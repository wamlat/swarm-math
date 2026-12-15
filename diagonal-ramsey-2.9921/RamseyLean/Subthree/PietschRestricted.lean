import Subthree.PietschFactor

/-! Section 34. Obtain one column law from the scalar exponential estimate on the retained rows. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Pietsch
open _root_.Matrix
variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]
  {ν : Weights V} {μ σ : Weights W} {L : W → V → ℝ}
  {K B C D R t : ℝ} {z : V → Vec I} {x u : Vec I} {Z : Matrix I I ℝ}

variable {γ : Weights V} {p δ c h : ℝ}

structure Control (σ : Weights W) (ν γ : Weights V) (L : W → V → ℝ) (B : ℝ) : Prop where
  pos : 0 < B
  ac : Ent.AC γ ν
  half : ∀ y, ν.mass y ≤ 2*γ.mass y
  test : ∀ f : V → ℝ, Weighted.energy σ (Ent.action ν L f) ≤ B^2*Weighted.energy γ f

def budget (p δ c h : ℝ) :=
  (2*h+2*√(3*exp (2*Ent.C p δ)))/(Ent.rate p δ c / 2)

def price (p δ c h : ℝ) := 2*(budget p δ c h*loss)

theorem restricted (H : Ent.Restricted μ ν L p δ c) (d : Ent.Density σ μ h) :
    ∃ γ, Control σ ν γ L (price p δ c h) := by
  have hp := H.positive
  have hn := d.nn
  have hb : 0 < budget p δ c h := by unfold budget; positivity
  have hc : Cube ν (columns σ L) (budget p δ c h) := by
    intro f hf
    apply le_of_sq_le_sq _ hb.le
    rw [column_mean,budget,div_pow,le_div_iff₀ (by positivity),mul_comm]
    apply (H.second d hf).trans
    rw [add_sq,mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    nlinarith only [sq_nonneg h,mul_nonneg hn (Real.sqrt_nonneg (3*exp (2*Ent.C p δ)))]
  obtain ⟨γ,ha,hh,ht⟩ := hc.factor hb
  refine ⟨γ,mul_pos (by norm_num) (mul_pos hb loss_pos),ha,hh,fun f => ?_⟩
  have he := ht f
  rw [column_mean] at he
  exact he


end Pietsch

end Subthree
