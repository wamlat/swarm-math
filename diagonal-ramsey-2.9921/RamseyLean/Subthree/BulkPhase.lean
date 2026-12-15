import Subthree.BulkClass

/-! Add one phase coordinate to the finite sign test to obtain a cosine with controlled squared lengths. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

def angle (x : Vec I) : I ⊕ Unit → ℝ := Sum.elim (fun i => 2*x i ()) (fun _ => π)
def phase (x : Vec I) : I ⊕ Unit → ℝ := Sum.elim (fun i => x i ()/2) (fun _ => 1/2)

lemma pair (x y : Vec I) :
    sin (∑ j, angle x j * phase y j) = cos ⟪x,y⟫ := by
  rw [Fintype.sum_sum_type,← Real.sin_add_pi_div_two ⟪x,y⟫,entries]
  simp only [angle,phase,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
  congr 2
  · exact sum_congr rfl fun _ _ => by ring
  ring

lemma angle_length (x : Vec I) : Signs.lengthSq (angle x) = 4*‖x‖^2 + π^2 := by
  rw [Signs.lengthSq,Fintype.sum_sum_type,squares,mul_sum]
  simp only [angle,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique]
  exact congrArg (· + π^2) (sum_congr rfl fun _ _ => by ring)

lemma phase_length {y : Vec I} (hy : ‖y‖ ≤ 1) : Signs.lengthSq (phase y) ≤ 1 := by
  rw [Signs.lengthSq,Fintype.sum_sum_type]
  simp only [phase,Sum.elim_inl,Sum.elim_inr,Fintype.sum_unique,div_pow,← sum_div,
    ← Tensor.squares]
  linarith only [pow_le_pow_left₀ (norm_nonneg _) hy 2]


end Bulk

end Subthree
