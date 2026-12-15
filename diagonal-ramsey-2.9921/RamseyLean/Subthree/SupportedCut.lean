import Subthree.NestedProjection

/-! Reduce the operator norm inside a prescribed subspace with an explicit additional dimension cost. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable [DecidableEq I] [DecidableEq J]

theorem supported_cut {A : Matrix I J ℝ} (hp : IsProj P) (ha : P*A = A)
    {K₁ : ℝ} (hk : 0 < K₁) :
    ∃ F : Matrix I I ℝ, IsProj F ∧ P*F = F ∧ Op (F*A) K₁ ∧
      K₁^2*((1-F).trace - (1-P).trace) ≤ ‖A‖^2 := by
  obtain ⟨e⟩ := spectrum A (show (0:ℝ) ≤ 1 by norm_num)
  have hd := pow_pos hk 2
  have hs := high_support e hd ha
  refine ⟨P-e.E (K₁^2),difference_proj hp (e.isProj _) hs,remainder_support hp hs,?_,?_⟩
  · have ho : Op ((1-e.E (K₁^2))*A) (√(K₁^2/1)) := e.E_compl zero_lt_one hd
    rw [Matrix.sub_mul,ha]
    rwa [div_one,Real.sqrt_sq hk.le,Matrix.sub_mul,Matrix.one_mul] at ho
  rw [trace_loss,add_sub_cancel_left]
  exact high_size e _

def cutLevel (D ε : ℝ) := 2*D/ε

lemma cut_level_pos (hd : 0 < D) (he : 0 < ε) : 0 < cutLevel D ε := by
  unfold cutLevel
  positivity

lemma trim_cost {u v : ℝ} (hd : 0 < D) (he : 0 < ε) (hv : v ≤ ε^2*n^2/2)
    (hu : cutLevel D ε ^ 2 * (u-v) ≤ D^2*n^2) :
    u ≤ ε^2*n^2 := by
  have hk := cut_level_pos hd he
  have hl : u-v ≤ ε^2*n^2/4 := by
    apply le_of_mul_le_mul_left _ (pow_pos hk 2)
    apply hu.trans_eq
    unfold cutLevel
    field_simp
    ring
  linarith only [hl,hv,sq_nonneg (ε*n)]

end Localize

end Residual

end Subthree.Frob
