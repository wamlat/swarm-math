import Subthree.SelectionLemma

/-! A finite random-sign lower estimate suffices in place of the Gaussian first-moment identity. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Pietsch
open _root_.Matrix
variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]
  {ν : Weights V} {μ σ : Weights W} {L : W → V → ℝ}
  {K B C D R t : ℝ} {z : V → Vec I} {x u : Vec I} {Z : Matrix I I ℝ}

open Coins Signs

def loss := 1 + fourthCost 1

lemma loss_pos : 0 < loss := by
  unfold loss fourthCost Weighted.momentBound
  positivity

variable [DecidableEq I]

def bit (b : I → Bool) : Vec I := Tensor.vec fun i => Signs.sign (b i)

lemma unit_sign (hx : ‖x‖ = 1) :
    1 ≤ (law fair I).mean (fun b => |⟪bit b,x⟫|) * loss := by
  let a := fun i => x i ()
  have ha : lengthSq a = 1 := by
    change (∑ i, (x i ())^2) = 1
    rw [← Tensor.squares,hx,one_pow]
  have e (b : I → Bool) : ⟪bit b,x⟫ = scalar a b := by
    rw [real_inner_comm,entries]
    rfl
  have h := sign_control (law fair I) (scalar a)
  simp only [Observe.sign_abs,scalar_sq,ha,one_pow] at h
  simp_rw [e]
  exact h.trans (mul_le_mul_of_nonneg_left (add_le_add_right (scalar_fourth a ha.le) _)
    (Weights.mean_nonneg _ (fun _ => abs_nonneg _)))

lemma sign_lower (x : Vec I) :
    ‖x‖ ≤ (law fair I).mean (fun b => |⟪bit b,x⟫|) * loss := by
  by_cases h : x = 0
  · simp [h,Weights.mean_const]
  have hn := norm_pos_iff.mpr h
  have he : ‖‖x‖⁻¹ • x‖ = 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ hn.ne']
  have hv := unit_sign he
  simp only [real_inner_smul_right,abs_mul,abs_of_pos (inv_pos.mpr hn),
    Weights.mean_scale,mul_assoc] at hv
  rwa [le_inv_mul_iff₀ hn,mul_one] at hv


end Pietsch

end Subthree
