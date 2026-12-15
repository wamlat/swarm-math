import Subthree.DominatePieces

/-! The pairing against an arbitrary regular square vanishes for every positive graph suboperator orthogonal to the quadratic class. -/
noncomputable section
namespace Subthree.Run
open Overlaps Real Filter Finset Frob Ultra
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {s : Setting} {P : Plan s} (R : Run P)

open Quad _root_.Matrix

theorem regular_square (j : Bool) {D : RowOp R.Row R.pwr}
    (hd : D.Positive) (hb : D.Dominated (R.matrixFactor j))
    (ho : D.elem ∈ (Generator.generated R.quadRows)ᗮ)
    {x : ∀ i, R.Row i → Tensor.Vec (R.quadIndex i)} {A B : ℝ} {k : ℕ}
    (ha : 1 ≤ A) (hb' : 0 ≤ B)
    (h : ∀ᶠ i in U, Fit (R.rowWeights i) (x i) (R.pwr i) A B ∧ Occupies (x i) (R.pwr i) k) :
    Tendsto (fun i => (R.pwr i:ℝ) * (R.rowWeights i).avg (fun w v =>
      ⟪x i w,x i v⟫^2 * R.kernel D i w v)) U (𝓝 0) := by
  have hc : Controlled (matrix R.rowWeights x x) := by
    apply Controlled.of_bound (C := A^2)
    filter_upwards [h] with i hi
    apply le_of_sq_le_sq _ (sq_nonneg _)
    rw [matrix,feature_norm]
    exact (R.rowWeights i).mean_le fun w => pow_le_pow_left₀ (sq_nonneg _)
      (pow_le_pow_left₀ (norm_nonneg _) (hi.1.length w) 2) 2
  let X : Seq (Mats R.Row (IJ R.quadIndex)) := Ultra.Seq.mk _ hc
  have hz := R.regular_kill j hd hb ho (X := X) (Eventually.of_forall fun _ => rfl) ha hb' h
  rw [RowOp.act,Maps.lift_image] at hz
  have ht := image_inner X ((D.left (IJ R.quadIndex)).sectionMap X)
  rw [hz,inner_zero_right] at ht
  apply ht.congr'
  filter_upwards with i
  change ⟪X.val i,D.T i * X.val i⟫ = _
  have he : ⟪X.val i,D.T i * X.val i⟫ = ⟪X.val i * (X.val i)ᵀ,D.T i⟫ := by
    rw [move_right,Matrix.transpose_transpose]
  rw [he,part_encode,real_inner_smul_right]
  change (R.pwr i:ℝ) * ⟪features (R.rowWeights i) (x i) (x i) *
    (features (R.rowWeights i) (x i) (x i))ᵀ,_⟫ = _
  rw [feature_kernel,encode_inner,Weights.avg_rows]
  simp only [pow_two]

end Subthree.Run
