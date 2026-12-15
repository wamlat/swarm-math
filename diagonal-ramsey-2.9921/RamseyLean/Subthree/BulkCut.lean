import Subthree.BulkRate

/-! Cut the row observation at a prescribed squared singular value. The trace controls the dimension of the retained space. -/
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

variable {p δ n : ℝ} {γ : Weights V}

variable {e ξ : ℝ} {X Y E : W → V → ℝ} {d : V → ℝ}

open Residual.Retain Residual.Localize
variable {A : Matrix W I ℝ} {B : Matrix I V ℝ} {P : Matrix I I ℝ}

lemma cut [DecidableEq I] (A : Matrix W I ℝ) (ht : 0 < t) :
    ∃ P : Matrix I I ℝ, IsProj P ∧ t*‖P‖^2 ≤ ‖A‖^2 ∧ Op (A*(1-P)) (√t) := by
  obtain ⟨P,Y,h⟩ := lower_cut (Localize.gram_pos A) (op_of_frob _) (norm_nonneg _) ht
  have hs := positive_support h.proj h.pos h.upper (by rw [Matrix.mul_smul,h.proj.square])
  have hF := h.proj.compl
  have hY : (1-P)*Y = 0 := by rw [Matrix.sub_mul,Matrix.one_mul,hs,sub_self]
  refine ⟨P,h.proj,?_,Op.of_gram ht.le ?_⟩
  · rw [← real_inner_self_eq_norm_sq,inner_trace,h.proj.gram,← real_inner_self_eq_norm_sq,
      inner_trace]
    exact h.trace
  have he : (A*(1-P))ᵀ*(A*(1-P)) = (1-P)*(Aᵀ*A - Y)*(1-P) := by
    rw [Matrix.transpose_mul,hF.symm,Matrix.mul_sub (1-P) (Aᵀ*A) Y,hY,sub_zero]
    simp only [Matrix.mul_assoc]
  rw [he]
  intro J _ X
  have ho : Op ((1-P)*(Aᵀ*A - Y)*(1-P)) (1*t*1) :=
    Op.trans (Op.trans hF.bound zero_le_one h.tail) (by positivity) hF.bound
  simpa only [one_mul,mul_one] using ho X


end Bulk

end Subthree
