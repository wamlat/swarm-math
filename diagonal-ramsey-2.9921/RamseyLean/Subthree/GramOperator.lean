import Subthree.RunLists

/-! A scaled product of a rectangular multiplier and its transpose
as a positive operator on the row space. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}
namespace Multiplier
variable {A : Multiplier I K} {t : ℕ → ℝ}

structure Scaling (A : Multiplier I K) (n : ℕ → ℕ) (t : ℕ → ℝ) : Prop where
  nn : ∀ i, 0 ≤ t i
  cap : ∀ i, t i ≤ 1
  size : Controlled (fun i => (n i:ℝ)⁻¹ • A.T i)

lemma Scaling.abs (h : A.Scaling n t) (i : ℕ) : |t i| ≤ 1 := by
  rw [abs_of_nonneg (h.nn i)]
  exact h.cap i

def square (h : A.Scaling n t) : RowOp I n where
  T i := t i • (A.T i * (A.T i)ᵀ)
  C := A.C * A.C
  nn := mul_nonneg A.nn A.nn
  bound := by
    filter_upwards [A.bound] with i hi
    have hg : Op (A.T i * (A.T i)ᵀ) (A.C*A.C) := Op.trans hi A.nn (Op.transpose hi A.nn)
    intro J _ X
    exact Op.weaken (Op.smul hg (t i))
      (mul_le_of_le_one_left (mul_nonneg A.nn A.nn) (h.abs i)) X
  hs := by
    obtain ⟨B,hB⟩ := h.size.bound
    apply Controlled.of_bound (C := A.C*B)
    filter_upwards [A.bound,hB] with i hi hb
    rw [smul_comm,← Matrix.mul_smul,← Matrix.transpose_smul,norm_smul,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (h.abs i)).trans
      ((hi _).trans (mul_le_mul_of_nonneg_left (by rwa [Matrix.frobenius_norm_transpose]) A.nn))

lemma Scaling.positive (h : A.Scaling n t) : (square h).Positive := by
  intro i
  simpa only [square,Matrix.conjTranspose_eq_transpose_of_trivial] using
    (Matrix.posSemidef_self_mul_conjTranspose (A.T i)).smul (h.nn i)

lemma Scaling.dominated (h : A.Scaling n t) : (square h).Dominated A := by
  filter_upwards with i
  simpa only [square,Matrix.conjTranspose_eq_transpose_of_trivial,sub_smul,one_smul] using
    (Matrix.posSemidef_self_mul_conjTranspose (A.T i)).smul (sub_nonneg.mpr (h.cap i))

end Multiplier
end Subthree.Frob
