import Subthree.FeatureBessel

/-! A logarithmic cost for each feature controls its contribution to spectral entropy. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

variable {Ω : Type} {H : Ω → W → ℝ} {e κ : W → ℝ} {γ : Ω → ℝ}

variable [DecidableEq W] {A : Axes W}

lemma code_scalar (h : a^2 ≤ b) (hc : 0 < c) :
    a^2*(-log b) ≤ a^2*(-log c) + c*(a^2/b) := by
  rcases ((sq_nonneg a).trans h).eq_or_lt with hh|hh
  · have ha := h.antisymm (hh.symm.trans_le (sq_nonneg a))
    simp [ha,← hh]
  have hl := Real.log_le_sub_one_of_pos (div_pos hc hh)
  rw [Real.log_div hc.ne' hh.ne'] at hl
  have ht := mul_le_mul_of_nonneg_left (hl.trans (sub_le_self _ zero_le_one)) (sq_nonneg a)
  rw [show c*(a^2/b) = a^2*(c/b) by ring]
  linarith only [ht]

lemma Expansion.code (h : Expansion (Matrix.diagonal e) H) (o : Ω) (hc : 0 < c) :
    ∑ i, H o i^2*(-log (e i)) ≤ (∑ i, H o i^2)*(-log c)+c := by
  apply (sum_le_sum (s := univ) fun i _ => code_scalar (h.diagonal_entry o i) hc).trans
  rw [sum_add_distrib,← sum_mul,← mul_sum]
  exact add_le_add le_rfl (mul_le_of_le_one_right hc.le (h.bessel o))

lemma mapped_norm (A : Axes W) (H : Ω → W → ℝ) (o : Ω) :
    ∑ i, mapped A.Qᵀ H o i^2 = ∑ i, H o i^2 := by
  have he : Tensor.vec (mapped A.Qᵀ H o) = A.Qᵀ*Tensor.vec (H o) := rfl
  rw [show ∑ i, mapped A.Qᵀ H o i^2 = ‖Tensor.vec (mapped A.Qᵀ H o)‖^2
      from (squares (Tensor.vec (mapped A.Qᵀ H o))).symm,he,A.ortho.transpose.norm_left]
  exact squares (Tensor.vec (H o))


end Coupling

end Subthree.Frob
