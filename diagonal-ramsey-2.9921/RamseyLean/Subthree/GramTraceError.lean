import Subthree.GramTicket

/-! Restore the predicted part of the coefficient Gram matrix by
paying its trace. The other error is controlled in Frobenius norm
on the unpadded coefficient space. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
open Overlaps Labels Observe
namespace Padded

variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {n k m : ℕ} {C D : ℝ}

open Mixed (residual sumSq)
variable [DecidableEq W] {f : W → I → ℝ} {z : W → W} {R : I → I → ℝ} {ε η : ℝ}

omit [DecidableEq W] in
lemma gram_distance (hn : 0 < n) (he : 0 ≤ η)
    (h : sumSq (fun l q => joint μ n f f l q - R l q)/(n:ℝ)^2 < η^2) :
    ‖(n:ℝ) • ((rows μ f)ᵀ * rows μ f) - Matrix.of R‖ ≤ η * (n:ℝ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,row_gram,norm_square]
  exact ((div_lt_iff₀ (by positivity : 0 < (n:ℝ)^2)).mp h).le

theorem gram_error (hf : Family μ f n k C) (he : 0 ≤ η)
    (hk : η * √(k:ℝ) ≤ ε/2)
    (h : sumSq (fun l q => joint μ n (residual μ z f) (residual μ z f) l q -
      R l q)/(n:ℝ)^2 < η^2)
    (hz : ‖rows μ (estimates μ z f)‖^2 ≤ (ε/2) * (n:ℝ)) :
    nuclear ((n:ℝ) • ((rows μ f)ᵀ * rows μ f) - Matrix.of R) ≤ ε * (n:ℝ)^2 := by
  let P := rows μ (estimates μ z f)
  let Q := rows μ (residual μ z f)
  have hid : (n:ℝ) • ((rows μ f)ᵀ * rows μ f) - Matrix.of R =
      ((n:ℝ) • (Qᵀ*Q) - Matrix.of R) + (n:ℝ) • (Pᵀ*P) := by
    unfold P Q
    rw [gram_subtract,smul_sub]
    abel
  rw [hid]
  have ha := nuclear_card ((n:ℝ) • (Qᵀ*Q) - Matrix.of R) hf.size
  have hb := gram_nuclear P (n:ℝ) (Nat.cast_nonneg _)
  apply (nuclear_add _ _).trans
  apply (add_le_add (ha.trans (mul_le_mul_of_nonneg_right (gram_distance hf.power he h)
    (by positivity))) (hb.trans (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)))).trans
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg (n:ℝ))]

end Padded
end Subthree.Frob
