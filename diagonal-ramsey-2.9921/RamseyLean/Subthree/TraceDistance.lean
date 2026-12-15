import Subthree.QuadraticInsertion

/-! Recover a trace approximation from a Hilbert approximation by
compressing to the common support on the right. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

lemma nuclear_right (X : Matrix I J ℝ) {P : Matrix J K ℝ} (hp : Op P 1) :
    nuclear (X*P) ≤ nuclear X := by
  apply nuclear_le
  intro Y hy
  rw [move_right]
  apply (le_abs_self _).trans
  apply trace_unit
  intro L _ Z
  simpa only [mul_one] using Op.trans hy zero_le_one (Op.transpose hp zero_le_one) Z

lemma compressed_gap (G Z Y P : Matrix I I ℝ) (hg : G*P = G)
    (hp : Op P 1) (n : ℕ) :
    nuclear ((n:ℝ) • G - Y*P) ≤
      (n:ℝ) * ‖G-Z‖ * ‖P‖ + nuclear ((n:ℝ) • Z - Y) := by
  have he : (n:ℝ) • G - Y*P =
      ((n:ℝ) • (G-Z))*P + ((n:ℝ) • Z - Y)*P := by
    rw [← Matrix.add_mul,smul_sub,sub_add_sub_cancel, Matrix.sub_mul,Matrix.smul_mul,hg]
  rw [he]
  apply (nuclear_add _ _).trans
  apply add_le_add _ (nuclear_right _ hp)
  have ht := factor_nuclear ((n:ℝ) • (G-Z)) Pᵀ
  rwa [Matrix.transpose_transpose,Matrix.frobenius_norm_transpose,norm_smul,
    Real.norm_of_nonneg (Nat.cast_nonneg _)] at ht

lemma compression_cost {ε δ c : ℝ} (hc : 0 ≤ c)
    (hd : 0 ≤ δ) (ht : δ ≤ ε/2/(c+1)) (n : ℕ) :
    (n:ℝ)*δ*(c*n) ≤ ε/2*(n:ℝ)^2 := by
  have hu : δ*c ≤ ε/2 := by
    apply (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd).trans
    exact (le_div_iff₀ (by positivity)).mp ht
  exact (show (n:ℝ)*δ*(c*n) = δ*c*(n:ℝ)^2 by ring).trans_le
    (mul_le_mul_of_nonneg_right hu (sq_nonneg _))

end Quad
end Subthree.Frob
