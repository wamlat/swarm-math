import Subthree.FeatureSelection

/-! Projection preserves mean stability. The available entropy budget gives twenty-two powers of epsilon. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Features
open _root_.Matrix Rates
variable {I J K W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype W] [Fintype V]
  {μ σ ρ τ : Weights W} {ν γ : Weights V}
  {n : ℕ} {B C D : ℝ} {z : W → Vec I} {x : W → Vec J} {y : W → Vec K}

omit [Fintype W] in
lemma Block.map (h : Block z x) {U : Matrix K J ℝ} (hu : Op U 1) :
    Block z (fun w => U*x w) := by
  obtain ⟨A,ha,he⟩ := h
  refine ⟨U*A,Op.compose_one hu ha,fun w => ?_⟩
  rw [Matrix.mul_assoc,he]

lemma Block.stable (h : Block z x) (hr : Ent.MeanStable ρ z B) (hb : 0 ≤ B) :
    Ent.MeanStable ρ x B := by
  obtain ⟨A,ha,he⟩ := h
  have ht (μ : Weights W) : meanVec μ x = A*meanVec μ z := by
    simp only [meanVec,Matrix.mul_sum,Matrix.mul_smul,he]
  intro τ ht'
  apply le_trans _ (hr τ ht')
  rw [ht,ht,← Matrix.mul_sub]
  apply mul_le_mul_of_nonneg_left _ hb
  exact pow_le_pow_left₀ (norm_nonneg _) ((ha _).trans_eq (one_mul _)) _

def Close (τ ρ : Weights W) (n : ℕ) :=
  Ent.AC τ ρ ∧ Ent.KL τ ρ ≤ (eps n ^ 6)⁻¹

lemma Block.mean (h : Block z x) (hr : Ent.RegularLaw ρ z n) (hn : 0 < n) (hc : Close τ ρ n) :
    ‖meanVec τ x - meanVec ρ x‖ ≤ eps n ^ 22 := by
  have he := eps_pos hn
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ (by positivity : 0 < √(n:ℝ))
  apply (h.stable hr.stable (Real.sqrt_nonneg _) τ hc.1).trans
  apply hc.2.trans
  rw [inv_eq_one_div,div_le_iff₀ (by positivity),← pow_mul,mul_assoc,← pow_add]
  exact (eps_sqrt hn).ge


end Features

end Subthree
