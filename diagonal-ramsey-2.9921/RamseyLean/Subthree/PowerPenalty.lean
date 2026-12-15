import Subthree.PowerDefect

/-! Bound the contribution of one higher power uniformly over all the column matrices and masks. -/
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

lemma Fit.penalty (h : Fit μ x n A B) (ha : 1 ≤ A) (ν : Weights V)
    (R : W → V → ℝ) {j : ℕ} (hj : 2 ≤ j) {M : V → Matrix I I ℝ}
    (hk : 0 ≤ K) (hm : ∀ y, ‖M y‖ ≤ K) (hf : ∀ y, |f y| ≤ 1) :
    -(K*A^2)^j * defect μ ν R x ≤
      μ.mean (fun i => ν.mean (fun y => R i y * (f y * ⟪x i,M y*x i⟫^j))) := by
  let g := fun y => ‖reacted μ R x j y‖
  have hb : ν.mean g ≤ (A^2)^j * defect μ ν R x := by
    apply le_of_sq_le_sq _ (by unfold defect; positivity)
    exact (Mixed.sq_mean ν g).trans (h.defect_bound ha ν R hj)
  rw [neg_mul,mul_pow,mul_assoc,μ.mean_comm ν
    (fun i y => R i y * (f y * ⟪x i,M y*x i⟫^j))]
  apply (neg_le_neg (mul_le_mul_of_nonneg_left hb (pow_nonneg hk j))).trans
  rw [← neg_mul,← Weights.mean_scale]
  apply ν.mean_mono
  intro y
  rw [neg_mul]
  simp_rw [mul_left_comm (R _ y) (f y),Weights.mean_scale]
  apply (neg_le_neg _).trans (neg_abs_le _)
  rw [abs_mul]
  apply (mul_le_of_le_one_left (abs_nonneg _) (hf y)).trans
  exact (reacted_test μ R x j y (M y)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hm y) _) (norm_nonneg _))

end Quad
end Subthree.Frob
