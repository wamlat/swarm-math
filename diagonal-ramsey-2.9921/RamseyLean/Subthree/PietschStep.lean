import Subthree.PietschMax

/-! A finite step controls the gain without differentiability at zero. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Pietsch
open _root_.Matrix
variable {I V W : Type} [Fintype I] [Fintype V] [Fintype W]
  {ν : Weights V} {μ σ : Weights W} {L : W → V → ℝ}
  {K B C D R t : ℝ} {z : V → Vec I} {x u : Vec I} {Z : Matrix I I ℝ}

lemma length_step {d a p : ℝ} (hd : 0 ≤ d) (hp : 0 ≤ p) (hD : 0 < D)
    (ht : t ∈ Set.Icc (0:ℝ) 1) (ha : t*a^2 ≤ D^2) (he : p^2 = (1-t)*d^2+t*a^2) :
    t*(a^2/(d+D)) ≤ 2*(p-(1-t)*d) := by
  have ht0 := ht.1
  have h := sub_nonneg.mpr ht.2
  have hm : ((1-t)*d)^2 ≤ (1-t)*d^2 := by
    rw [mul_pow,sq (1-t)]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right h (by linarith)) (sq_nonneg _)
  have h1 : (1-t)*d ≤ p := le_of_sq_le_sq (hm.trans ((le_add_of_nonneg_right
    (mul_nonneg ht0 (sq_nonneg a))).trans_eq he.symm)) hp
  have h2 : p ≤ d+D := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [he]
    nlinarith only [ha,mul_nonneg hd hD.le,mul_nonneg ht0 (sq_nonneg d)]
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  calc
    _ ≤ (p-(1-t)*d)*(p+(1-t)*d) := by nlinarith only [hm,he]
    _ ≤ (p-(1-t)*d)*(2*(d+D)) := by
      apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr h1)
      nlinarith only [h2,mul_nonneg ht0 hd,hD.le]
    _ = _ := by ring


end Pietsch

end Subthree
