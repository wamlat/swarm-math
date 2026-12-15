import Subthree.LoebRotateFamily

/-! The Laplace transform at unit rates is invariant under orthogonal coordinates, so the diagonal identity applies. -/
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

theorem laplace_rotate (ν : Measure Ω) (H : J → Ω → ℝ)
    (hm : M * Mᵀ = Matrix.diagonal t) :
    laplaceSq ν (rotated H M) 1 = laplaceSq ν H t := by
  apply integral_congr_ae
  filter_upwards with ω
  simp only [decay,Pi.one_apply,one_mul,rotated_squared,hm]
  rw [Matrix.dotProduct_mulVec]
  congr 2
  exact sum_congr rfl fun j _ => by
    rw [Matrix.vecMul_diagonal,mul_comm (H j ω)]
    simp only [squared,sq,mul_assoc]

theorem radius_transform [IsProbabilityMeasure ν] (h : Family ν H) :
    laplaceSq ν H 1 ^ 2 * (1 + (2:ℝ) • gram ν H).det = 1 := by
  obtain ⟨Q,d,hq,hd⟩ := eigenbasis _ h.gram_pos.isHermitian
  have ht := diagonal_transform (h.rotated Q) ((gram_rotate h Q).trans hd)
  have he : Q * Qᵀ = Matrix.diagonal (1 : J → ℝ) := hq.right.trans Matrix.diagonal_one.symm
  rw [laplace_rotate ν H he] at ht
  have hs := det_shift hq hd 1 2
  rw [one_smul] at hs
  rw [hs]
  exact ht

end Subthree.Frob.Loeb
