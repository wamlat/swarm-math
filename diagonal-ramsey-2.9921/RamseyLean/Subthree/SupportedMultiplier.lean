import Subthree.ClosedTraceEstimate

/-! Symmetric coefficient matrices supported on linearly many single
slots act on all subgaussian families after any fixed bounded rescaling. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

def Supported (M : Matrix I I ℝ) (n k : ℕ) :=
  ∃ S : Finset I, S.card ≤ k*n ∧ ∀ i, i ∉ S → ∀ j, M i j = 0

omit [Fintype W] in
lemma Supported.image {M : Matrix I I ℝ} (h : Supported M n k) (x : W → Vec I) :
    Occupies (fun w => M*x w) n k := by
  obtain ⟨S,hS,hs⟩ := h
  exact ⟨S,hS,fun w i hi => by simp [Matrix.mul_apply,hs i hi]⟩

variable [DecidableEq I]

def maskOn (S : Finset I) : Matrix I I ℝ :=
  Matrix.diagonal fun i => if i ∈ S then (1:ℝ) else 0

omit [Fintype I] in
lemma mask_support {S : Finset I} (h : S.card ≤ k*n) : Supported (maskOn S) n k := by
  refine ⟨S,h,fun i hi j => ?_⟩
  simp [maskOn,Matrix.diagonal_apply,hi]

lemma mask_op (S : Finset I) : Op (maskOn S) 1 :=
  Op.diag zero_le_one (fun i => by split <;> simp)

omit [Fintype I] in
lemma support_kron (S : Finset I) : support S = kron (maskOn S) (maskOn S) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  change support S (i,j) (k,l) = maskOn S i k * maskOn S j l
  simp only [support,maskOn,Matrix.diagonal_apply,Prod.mk.injEq,mem_product]
  split_ifs <;> simp_all

end Quad
end Subthree.Frob
