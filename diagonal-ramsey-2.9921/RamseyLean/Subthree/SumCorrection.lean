import Subthree.UpperProjection

/-! Accumulate mean squared errors in a common scale and split tensor products across a sum. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

namespace Slots
open Tensor Overlaps Coupling

variable {I J K L W V : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  [Fintype W] [Fintype V] {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : V → Vec J}
  {Z : Matrix L K ℝ} {a b c d : ℝ} {e : I × J ≃ K}

open Residual
variable {u v : W → Vec I} {G H : ℕ → ℝ} {p : ℕ} {N M L₀ : ℝ}

lemma energy_add (hu : energy μ u ≤ a*M) (hv : energy μ v ≤ b*M) :
    energy μ (fun i => u i + v i) ≤ (2*(a+b))*M := by
  have hh (i : W) : ‖u i+v i‖^2 ≤ 2*(‖u i‖^2+‖v i‖^2) := by
    apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans
    linarith only [sq_nonneg (‖u i‖-‖v i‖)]
  apply (μ.mean_mono hh).trans
  rw [Weights.mean_scale,Weights.mean_add,mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add hu hv) zero_le_two

lemma energy_add_div (hu : energy μ u ≤ a*N/L₀) (hv : energy μ v ≤ b*N/L₀) :
    energy μ (fun i => u i + v i) ≤ (2*(a+b))*N/L₀ := by
  rw [mul_div_assoc] at hu hv ⊢
  exact energy_add hu hv

omit [Fintype I] [Fintype J] [Fintype K] in
lemma box_add (e : I × J ≃ K) (u v : Vec I) (z : Vec J) :
    Tensor.box e (u+v) z = Tensor.box e u z + Tensor.box e v z := by
  ext k
  exact add_mul _ _ _

omit [Fintype I] [Fintype J] in
lemma energy_box_add {y : W → Vec J}
    (hu : energy μ (fun i => Z*Tensor.box e (u i) (y i)) ≤ a*N/L₀)
    (hv : energy μ (fun i => Z*Tensor.box e (v i) (y i)) ≤ b*N/L₀) :
    energy μ (fun i => Z*Tensor.box e (u i + v i) (y i)) ≤ (2*(a+b))*N/L₀ := by
  simp only [box_add,Matrix.mul_add]
  exact energy_add_div hu hv

end Slots

end Subthree.Frob
