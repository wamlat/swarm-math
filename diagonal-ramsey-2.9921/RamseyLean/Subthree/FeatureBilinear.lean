import Subthree.FeatureMean

/-! Lift a rectangular mixed test to the ambient observation, paying no extra operator or Frobenius norm. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Features
open _root_.Matrix Rates
variable {I J K W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype W] [Fintype V]
  {μ σ ρ τ : Weights W} {ν γ : Weights V}
  {n : ℕ} {B C D : ℝ} {z : W → Vec I} {x : W → Vec J} {y : W → Vec K}

theorem Block.bilinear_unit (hx : Block z x) (hy : Block z y) (hr : Ent.RegularLaw ρ z n)
    (hc : Close τ ρ n) {A : Matrix J K ℝ} (ha : Op A 1) (hf : ‖A‖ ≤ (n:ℝ)^3) :
    |τ.mean (fun w => ⟪x w,A*y w⟫) - ρ.mean (fun w => ⟪x w,A*y w⟫)| ≤ eps n ^ 20 := by
  obtain ⟨U,hu,he⟩ := hx
  obtain ⟨V,hv,he'⟩ := hy
  have ho : Op (Uᵀ*(A*V)) 1 :=
    Op.compose_one (Op.transpose hu zero_le_one) (Op.compose_one ha hv)
  have hn : ‖Uᵀ*(A*V)‖ ≤ (n:ℝ)^3 := by
    have h := Op.transpose hu zero_le_one (A*V)
    rw [one_mul] at h
    have g := Op.right hv zero_le_one A
    rw [one_mul] at g
    exact h.trans (g.trans hf)
  have e (w) : ⟪z w,Uᵀ*(A*V)*z w⟫ = ⟪x w,A*y w⟫ := by
    rw [Matrix.mul_assoc,← move_left,Matrix.mul_assoc,he,he']
  have h := hr.test τ hc.1 hc.2 _ ho hn
  simpa only [e] using h

theorem Block.bilinear (hx : Block z x) (hy : Block z y) (hr : Ent.RegularLaw ρ z n)
    (hc : Close τ ρ n) {A : Matrix J K ℝ} (hb : 0 < B)
    (ha : Op A B) (hf : ‖A‖ ≤ B*(n:ℝ)^3) :
    |τ.mean (fun w => ⟪x w,A*y w⟫) - ρ.mean (fun w => ⟪x w,A*y w⟫)| ≤ B*eps n ^ 20 := by
  have hs : Op (B⁻¹ • A) 1 := by
    intro L _ X
    simpa only [abs_of_pos (inv_pos.mpr hb),inv_mul_cancel₀ hb.ne'] using Op.smul ha B⁻¹ X
  have hn : ‖B⁻¹ • A‖ ≤ (n:ℝ)^3 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb]
    exact hf
  have h := hx.bilinear_unit hy hr hc hs hn
  simp only [Matrix.smul_mul,real_inner_smul_right,Weights.mean_scale,← mul_sub,abs_mul,
    abs_of_pos (inv_pos.mpr hb),inv_mul_le_iff₀ hb] at h
  exact h


end Features

end Subthree
