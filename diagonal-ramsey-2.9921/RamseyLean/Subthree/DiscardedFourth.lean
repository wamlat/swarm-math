import Subthree.SmallRangeCost

/-! A split at the scale itself interpolates the discarded second and eighth moments. -/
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

lemma scalar_fourth (L₀ x : ℝ) : L₀^4*x^4 ≤ L₀^6*x^2+x^8 := by
  rcases le_total (x^2) (L₀^2) with h|h
  · have he := mul_le_mul_of_nonneg_left h
      (mul_nonneg (by positivity : 0 ≤ L₀^4) (sq_nonneg x))
    linarith only [he,show 0 ≤ x^8 by positivity]
  · have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) h 2)
      (by positivity : 0 ≤ x^4)
    linarith only [he,show 0 ≤ L₀^6*x^2 by positivity]

lemma discarded_fourth (hx : L₀^6 * gramMoment μ x 2 ≤ a) (hm : gramMoment μ x 8 ≤ b) :
    L₀^4 * gramMoment μ x 4 ≤ a+b := by
  apply le_trans _ (add_le_add hx hm)
  rw [gramMoment,gramMoment,gramMoment,← Weights.avg_scale,← Weights.avg_scale,
    ← Weights.avg_add]
  exact μ.avg_mono fun _ _ => scalar_fourth _ _

lemma discarded_box {v : W → Vec J}
    (hx : L₀^4 * gramMoment μ x 4 ≤ a) (hv : gramMoment μ v 4 ≤ b) (e : I × J ≃ K) :
    L₀^2 * gramMoment μ (fun i => Tensor.box e (x i) (v i)) 2 ≤ a+b := by
  apply le_trans _ (add_le_add hx hv)
  rw [gramMoment,gramMoment,gramMoment,← Weights.avg_scale,← Weights.avg_scale,
    ← Weights.avg_add]
  apply μ.avg_mono
  intro i j
  simp only [kernel,box_inner]
  nlinarith only [sq_nonneg (L₀^2*⟪x i,x j⟫^2-⟪v i,v j⟫^2),
    sq_nonneg (L₀*⟪x i,x j⟫*⟪v i,v j⟫)]

end Slots

end Subthree.Frob
