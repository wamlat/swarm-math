import Subthree.LoebGramInverse

/-! Factor a nonnegative quadratic form through a possibly singular covariance matrix whenever it vanishes on the covariance kernel. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open _root_.Matrix
variable {J : Type} [Fintype J] [DecidableEq J] {M N T : Matrix J J ℝ}

theorem gram_factor (hn : N.PosSemidef) : ∃ L : Matrix J J ℝ, Lᵀ * L = N := by
  obtain ⟨Q,d,hq,he⟩ := eigenbasis N hn.isHermitian
  have hd : ∀ i, 0 ≤ d i := by
    have ht := hn.conjTranspose_mul_mul_same Q
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,he,Matrix.posSemidef_diagonal_iff] at ht
    exact ht
  refine ⟨Matrix.diagonal (fun i => √(d i)) * Qᵀ,?_⟩
  rw [Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.diagonal_transpose,
    ← Matrix.mul_assoc,Matrix.mul_assoc Q,Matrix.diagonal_mul_diagonal]
  simp_rw [Real.mul_self_sqrt (hd _)]
  rw [← he,undo_rotation Q hq]

theorem kernel_factor (hm : M.IsHermitian) (hn : N.PosSemidef)
    (hk : ∀ x, M *ᵥ x = 0 → star x ⬝ᵥ N *ᵥ x = 0) :
    ∃ C : Matrix J J ℝ, ∀ x, star x ⬝ᵥ N *ᵥ x = ∑ i, (C *ᵥ M *ᵥ x) i ^ 2 := by
  obtain ⟨L,rfl⟩ := gram_factor hn
  obtain ⟨T,ht⟩ := inner_inverse hm
  have he (x : J → ℝ) : star x ⬝ᵥ (Lᵀ * L) *ᵥ x = (L *ᵥ x) ⬝ᵥ (L *ᵥ x) := by
    rw [star_trivial,← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec,← Matrix.mulVec_transpose,
      Matrix.transpose_transpose]
  refine ⟨L*T,fun x => ?_⟩
  have hz := hk (x - T *ᵥ M *ᵥ x) (by
    rw [Matrix.mulVec_sub,Matrix.mulVec_mulVec _ M T,Matrix.mulVec_mulVec,ht,sub_self])
  rw [he,dotProduct_self_eq_zero,Matrix.mulVec_sub,sub_eq_zero,
    Matrix.mulVec_mulVec _ L T] at hz
  rw [he,hz]
  simp only [dotProduct,sq]

end Subthree.Frob.Loeb
