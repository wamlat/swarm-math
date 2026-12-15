import Subthree.ConePair

/-! Mean square errors in two responses control the negative contribution to the pairing. -/
noncomputable section
namespace Subthree.Ent
open Overlaps Real Finset MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal
namespace Normal
open Subthree.Regular.Rescale Subthree.Regular.Frame
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] [DecidableEq I] {Q : Matrix I I ℝ}

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b t : ℝ}

variable {x : W → Vec I} {A K n B ε : ℝ}

variable {D H p : ℝ}

variable {c η δ : ℝ}

variable {z : W → Vec I}

theorem Near.pair (h : Near μ L ν x c (t^2)) (g : Near μ L ν z c (t^2))
    (hc : 0 ≤ c) (ht : 0 ≤ t) :
    -(t^2 + 2*c*t) ≤ ν.mean (fun y => ⟪answer μ L x y,answer μ L z y⟫) := by
  obtain ⟨P,hp,hp',hu⟩ := h
  obtain ⟨Q,hq,hq',hv⟩ := g
  let F y := ‖answer μ L x y - P y‖
  let G y := ‖answer μ L z y - Q y‖
  have h₁ : ν.mean F ≤ t := le_of_sq_le_sq ((Mixed.sq_mean _ _).trans hu) ht
  have h₂ : ν.mean G ≤ t := le_of_sq_le_sq ((Mixed.sq_mean _ _).trans hv) ht
  have h₃ : ν.mean (fun y => (-1)*⟪answer μ L x y,answer μ L z y⟫) ≤
      ν.mean (fun y => (2:ℝ)⁻¹*(F y ^ 2 + G y ^ 2) + c*(F y+G y)) := by
    refine ν.mean_mono fun y => ?_
    rw [neg_one_mul,inv_mul_eq_div]
    exact cone_pair (hp y) (hq y) (hp' y) (hq' y) _ _
  rw [Weights.mean_scale,Weights.mean_add,Weights.mean_scale,Weights.mean_add,
    Weights.mean_scale,Weights.mean_add] at h₃
  change ν.mean (fun y => F y ^ 2) ≤ _ at hu
  change ν.mean (fun y => G y ^ 2) ≤ _ at hv
  linarith only [h₃,hu,hv,mul_le_mul_of_nonneg_left (add_le_add h₁ h₂) hc]

end Normal
end Subthree.Ent
