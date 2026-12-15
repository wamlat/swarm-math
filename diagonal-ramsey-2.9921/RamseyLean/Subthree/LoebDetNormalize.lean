import Subthree.LoebDetMean

/-! Equal determinant endpoints of a positive semidefinite segment give a lower bound throughout it. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open ProbabilityTheory
variable {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
variable {J : Type} [Fintype J] {H : J → Ω → ℝ}
  {P : J → ExpSum} {t z : J → ℝ} {s : Finset J}
open _root_.Matrix
variable {M N : Matrix J J ℝ} {p : J → Bool} {u v : ℝ}
variable [DecidableEq J]

lemma normalize_pos (hm : M.PosSemidef) (h : M.det ≠ 0) :
    ∃ C : Matrix J J ℝ, Cᵀ * M * C = 1 := by
  obtain ⟨S⟩ := positive_root hm
  have hd : IsUnit S.S.det := by
    rw [← S.square,det_mul] at h
    exact isUnit_iff_ne_zero.mpr (left_ne_zero_of_mul h)
  refine ⟨S.S⁻¹,?_⟩
  conv_lhs => arg 1; arg 2; rw [← S.gram]
  rw [← Matrix.mul_assoc,← Matrix.transpose_mul,
    Matrix.mul_nonsing_inv _ hd,Matrix.transpose_one,Matrix.one_mul,Matrix.mul_nonsing_inv _ hd]

lemma det_scaled (C : Matrix J J ℝ) (hc : Cᵀ * M * C = 1) (N : Matrix J J ℝ) :
    M.det * (Cᵀ * N * C).det = N.det := by
  have he := congrArg Matrix.det hc
  rw [det_mul,det_mul,det_one] at he
  rw [det_mul,det_mul]
  calc
    _ = (Cᵀ.det * M.det * C.det) * N.det := by ring
    _ = _ := by rw [he,one_mul]

theorem det_mean (hm : M.PosSemidef) (hn : N.PosSemidef) (he : M.det = N.det)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u + v = 1) :
    M.det ≤ (u • M + v • N).det := by
  by_cases hz : M.det = 0
  · rw [hz]
    exact ((hm.smul hu).add (hn.smul hv)).det_nonneg
  obtain ⟨C,hc⟩ := normalize_pos hm hz
  have hp := hn.conjTranspose_mul_mul_same C
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hp
  have hd : (Cᵀ * N * C).det = 1 := by
    apply mul_left_cancel₀ hz
    rw [det_scaled C hc,mul_one,he]
  have ht := mul_le_mul_of_nonneg_left (det_mean_identity hp hd hu hv hw) hm.det_nonneg
  rw [mul_one] at ht
  rw [← det_scaled C hc (u • M + v • N),Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,
    Matrix.mul_smul,Matrix.smul_mul,Matrix.smul_mul,hc]
  exact ht

end Subthree.Frob.Loeb
