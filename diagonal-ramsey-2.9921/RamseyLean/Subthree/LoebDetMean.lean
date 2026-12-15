import Subthree.LoebDetRotate

/-! Weighted AM–GM on eigenvalues gives the determinant lower bound after normalizing one endpoint to the identity. -/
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

lemma det_mean_identity (hm : M.PosSemidef) (hd : M.det = 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : u + v = 1) :
    1 ≤ (u • (1 : Matrix J J ℝ) + v • M).det := by
  obtain ⟨Q,d,hq,he⟩ := eigenbasis M hm.isHermitian
  have hn : ∀ i, 0 ≤ d i := by
    have ht := hm.conjTranspose_mul_mul_same Q
    rw [Matrix.conjTranspose_eq_transpose_of_trivial,he,Matrix.posSemidef_diagonal_iff] at ht
    exact ht
  have hp : ∏ i, d i = 1 := by
    rw [← Matrix.det_diagonal,← he,det_turn hq,hd]
  rw [det_shift hq he]
  have hs : (∏ i, d i ^ v) = 1 := by
    rw [Real.finsetProd_rpow _ _ (fun i _ => hn i),hp,Real.one_rpow]
  rw [← hs]
  apply Finset.prod_le_prod₀ (fun i _ => Real.rpow_nonneg (hn i) _)
  intro i _
  simpa only [Real.one_rpow,one_mul,mul_one] using
    Real.geom_mean_le_arith_mean2_weighted hu hv zero_le_one (hn i) hw

end Subthree.Frob.Loeb
