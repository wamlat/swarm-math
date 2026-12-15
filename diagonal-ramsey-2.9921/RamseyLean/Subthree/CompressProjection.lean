import Subthree.RoundProjection

/-! Make two finite projections orthogonal by compressing and
rounding the second one. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

variable [DecidableEq J]

namespace IsProj
variable {E F : Matrix J J ℝ} (he : IsProj E) (hf : IsProj F)
include hf

omit [DecidableEq J] in
lemma gram : Fᵀ*F = F := by rw [hf.symm,hf.square]

lemma bits {q : Axes J} {e : J → ℝ} (h : q.mat e = F) : ∀ i, e i * e i = e i := by
  have hs : q.mat (fun j => e j * e j) = q.mat e := by rw [q.mul,h,hf.square]
  have hd := congrArg (fun X => q.Qᵀ*X*q.Q) hs
  simp only [q.diag] at hd
  exact fun i => congrFun (Matrix.diagonal_injective hd) i

include he

lemma compression : ‖(1-E)*F*(1-E)-F‖ ≤ 2*‖E*F‖ := by
  have hid : (1-E)*F*(1-E)-F = -((1-E)*(F*E))-E*F := by
    rw [Matrix.mul_sub,Matrix.mul_one,← Matrix.mul_assoc,Matrix.sub_mul,Matrix.one_mul]
    abel
  rw [hid,two_mul]
  apply (norm_sub_le _ _).trans
  rw [norm_neg]
  apply add_le_add _ le_rfl
  apply (he.compl.bound _).trans
  rw [one_mul,← Matrix.frobenius_norm_transpose (F*E),Matrix.transpose_mul,he.symm,hf.symm]

theorem disjoin :
    ∃ R : Matrix J J ℝ, IsProj R ∧ E*R = 0 ∧ ‖R-F‖ ≤ 4*‖E*F‖ := by
  have hs : ((1-E)*F*(1-E))ᵀ = (1-E)*F*(1-E) := by
    rw [Matrix.transpose_mul,Matrix.transpose_mul,he.compl.symm,hf.symm,Matrix.mul_assoc]
  obtain ⟨p,d,hp⟩ := axes _ hs
  obtain ⟨q,e,hq⟩ := axes _ hf.symm
  refine ⟨_,p.bit_proj d,p.bit_kernel d ?_,?_⟩
  · rw [hp,← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_sub E 1 E,Matrix.mul_one,he.square,
      sub_self,Matrix.zero_mul,Matrix.zero_mul]
  have ht := p.bit_defect q d e (hf.bits hq)
  rw [hq,hp] at ht
  exact ht.trans ((mul_le_mul_of_nonneg_left (he.compression hf) (by norm_num : (0:ℝ) ≤ 2)).trans_eq
    (by ring))

end IsProj
end Subthree.Frob
