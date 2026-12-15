import Subthree.CoefficientSystem

/-! Symmetrize the trace approximation before passing to the
bounded reciprocal. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

lemma nuclear_le {X : Matrix I J ℝ} {c : ℝ} (h : ∀ Y, Op Y 1 → ⟪X,Y⟫ ≤ c) :
    nuclear X ≤ c := by
  obtain ⟨Y,hy,he⟩ := (nuclear_dual X).1
  exact he.symm.trans_le (h _ hy)

lemma trace_unit (X : Matrix I J ℝ) {Y : Matrix I J ℝ} (h : Op Y 1) :
    |⟪X,Y⟫| ≤ nuclear X := ((nuclear_dual X).2 1 zero_le_one _ h).trans_eq (one_mul _)

lemma nuclear_smul (r : ℝ) (X : Matrix I J ℝ) : nuclear (r • X) ≤ |r| * nuclear X := by
  apply nuclear_le
  intro Y hy
  apply (le_abs_self _).trans
  rw [real_inner_smul_left,abs_mul]
  exact mul_le_mul_of_nonneg_left (trace_unit _ hy) (abs_nonneg _)

lemma nuclear_transpose (X : Matrix I J ℝ) : nuclear Xᵀ ≤ nuclear X := by
  apply nuclear_le
  intro Y hy
  rw [← inner_transpose Xᵀ Y,Matrix.transpose_transpose]
  exact (le_abs_self _).trans (trace_unit _ (Op.transpose hy zero_le_one))

lemma symm_cost {A : Matrix J J ℝ} (ha : Aᵀ = A) (B : Matrix J J ℝ) :
    nuclear (A- (1/2:ℝ) • (B+Bᵀ)) ≤ nuclear (A-B) := by
  have he : A- (1/2:ℝ) • (B+Bᵀ) = (1/2:ℝ) • ((A-B)+(A-B)ᵀ) := by
    rw [Matrix.transpose_sub,ha]
    ext i j
    simp only [Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.sub_apply]
    ring
  rw [he]
  apply (nuclear_smul _ _).trans
  have ht := nuclear_add (A-B) (A-B)ᵀ
  linarith only [show |(1/2:ℝ)| * nuclear ((A-B)+(A-B)ᵀ) ≤
      (1/2:ℝ) * (nuclear (A-B)+nuclear (A-B)) by
    rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    exact mul_le_mul_of_nonneg_left (ht.trans (add_le_add le_rfl (nuclear_transpose _))) (by norm_num)]

end Subthree.Frob
end
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

variable [∀ i, DecidableEq (J i)]

namespace Coeff
variable {F : Coeff J} {A : ∀ i, Mats J J i}

lemma Approximates.symmetric (h : F.Approximates n A) (ha : ∀ i, (A i)ᵀ = A i)
    {ε : ℝ} (he : 0 < ε) :
    ∃ B ∈ F.carrier, (∀ i, (B i)ᵀ = B i) ∧ ∀ᶠ i in U,
      nuclear (A i-B i) ≤ ε*(n i:ℝ)^2 := by
  obtain ⟨B,hb,hc⟩ := h ε he
  refine ⟨_,F.scale (1/2) (F.plus hb (F.adj hb)),?_,?_⟩
  · intro i
    rw [Matrix.transpose_smul,Matrix.transpose_add,Matrix.transpose_transpose,add_comm]
  exact hc.mono fun i hi => (symm_cost (ha i) (B i)).trans hi

end Coeff
end Subthree.Frob
