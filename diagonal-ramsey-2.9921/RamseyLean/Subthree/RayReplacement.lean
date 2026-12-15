import Subthree.PredictionCost

/-! Replacing an outer product by the outer product of its residual costs at most nine times the length squared times the predictable energy. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

open Ent.Normal
variable [DecidableEq I] {P Q : Matrix I I ℝ} {v : Vec I} {c d : ℝ} {k m : ℕ}

namespace Partition
open Observe
variable {M T : W → Matrix I I ℝ} {z : W → W} {η : ℝ}

lemma dyad_distance (x y : Vec I) :
    ‖dyad x - dyad y‖ ≤ (‖x‖+‖y‖)*‖x-y‖ := by
  have h : dyad x - dyad y = x*(x-y)ᵀ + (x-y)*yᵀ := by
    rw [dyad,dyad,Matrix.transpose_sub,Matrix.mul_sub,Matrix.sub_mul]
    abel
  rw [h,add_mul,mul_comm ‖y‖]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · simpa only [Matrix.frobenius_norm_transpose] using op_of_frob x (x-y)ᵀ
  simpa using op_of_frob (x-y) yᵀ

variable [DecidableEq W]

lemma ray_error (h : Cap μ M T m k c (t^2)) (ht : 0 ≤ t) (hc : 0 ≤ c)
    (hx : ∀ i, (T i - dyad (x i)).PosSemidef) (he : (energy μ M z)^2 ≤ t^4) :
    μ.mean (fun i => ‖dyad (x i) - dyad (noise μ z x i)‖^2) ≤ 18*c*t := by
  have hl := (h.dominated hx).2
  refine le_trans ?_ ((mul_le_mul_of_nonneg_left (small_ray h ht hx he)
    (by positivity : 0 ≤ (3*√c)^2)).trans_eq ?_)
  · rw [energy,← Weights.mean_scale]
    refine μ.mean_mono fun i => ?_
    rw [← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    apply (dyad_distance _ _).trans
    have hg := add_le_add (hl i) (noise_length μ z hl i)
    rw [show x i - noise μ z x i = guess μ z x i from sub_sub_cancel _ _]
    exact mul_le_mul_of_nonneg_right (hg.trans_eq (by ring)) (norm_nonneg _)
  rw [mul_pow,Real.sq_sqrt hc]
  ring


end Partition

end Quad
end Subthree.Frob
