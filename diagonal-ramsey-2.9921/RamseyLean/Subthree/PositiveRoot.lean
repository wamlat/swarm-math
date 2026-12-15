import Subthree.RootCommutator

/-! Concrete positive square roots with a dimension-free estimate
for every inserted matrix. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

structure PositiveRoot (M : Matrix I I ℝ) where
  S : Matrix I I ℝ
  pos : S.PosSemidef
  symm : Sᵀ = S
  square : S*S = M
  estimate : ∀ E : Matrix I I ℝ, ‖M*E - S*E*S‖ ≤ ‖M*E-E*M‖

omit [Fintype I] in
lemma positive_symm {M : Matrix I I ℝ} (h : M.PosSemidef) : Mᵀ = M := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using h.isHermitian.eq

lemma IsProj.pos {P : Matrix I I ℝ} (h : IsProj P) : P.PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,h.gram] using
    Matrix.posSemidef_conjTranspose_mul_self P

theorem positive_root {M : Matrix I I ℝ} (h : M.PosSemidef) : Nonempty (PositiveRoot M) := by
  classical
  obtain ⟨q,d,rfl⟩ := axes M (positive_symm h)
  have hn : ∀ i, 0 ≤ d i := by
    have he := h.conjTranspose_mul_mul_same q.Q
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,q.diag,Matrix.posSemidef_diagonal_iff] at he
    exact he
  refine ⟨q.root d,?_,q.root_symm d,q.root_mul d hn,q.root_estimate d hn⟩
  have hd : (Matrix.diagonal (fun i => √(d i))).PosSemidef :=
    Matrix.posSemidef_diagonal_iff.mpr (fun i => Real.sqrt_nonneg _)
  simpa only [Axes.root,Axes.mat,Matrix.conjTranspose_eq_transpose_of_trivial] using
    hd.mul_mul_conjTranspose_same q.Q

namespace PositiveRoot
variable {M E : Matrix I I ℝ} (s : PositiveRoot M)

lemma op {c : ℝ} (hc : 0 ≤ c) (h : Op M c) : Op s.S (√c) := by
  intro _ _ X
  apply le_of_sq_le_sq _ (by positivity)
  rw [← real_inner_self_eq_norm_sq,move_left,s.symm,← Matrix.mul_assoc,s.square,
    mul_pow,Real.sq_sqrt hc,sq,mul_comm c,mul_assoc]
  exact (inner_le _ _).trans (mul_le_mul_of_nonneg_left
    ((h X).trans_eq (mul_comm _ _)) (norm_nonneg _))

lemma gram : s.Sᵀ*s.S = M := by rw [s.symm,s.square]

lemma sandwich (h : IsProj E) : (s.S*E*s.S).PosSemidef := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial,s.symm] using
    h.pos.conjTranspose_mul_mul_same s.S

lemma contract (h : IsProj E) : ‖s.S*E*s.S‖ ≤ ‖M‖ := by
  have he := sandwich_norm s.S s.S zero_le_one h.bound
  rwa [s.gram,s.symm,one_mul,Real.sqrt_mul_self (norm_nonneg _)] at he

end PositiveRoot
end Subthree.Frob
