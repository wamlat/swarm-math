import Subthree.SplitPairing

/-! Use spectral compactness to bound a pairing against the second feature Gram matrix. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Residual
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {y : W → Vec J}
  {R S : W → W → ℝ} {T : W → V → ℝ} {s n r u η c a b C : ℝ}

namespace Retain
variable {d q B M ξ ε δ η₁ D : ℝ}
  {X : Matrix I J ℝ} {Y : Matrix J K ℝ} {A : Matrix I J ℝ} {Z : Matrix K L ℝ}

variable [DecidableEq I] [DecidableEq W] {F : Matrix J W ℝ} {ρ : ℝ}
open Band

lemma low_mul (μ : Weights W) (x : W → Vec I) (δ : ℝ) :
    low μ x δ * secondMoment μ x = tailMatrix μ x δ := by
  have hh : (axesOf μ x).q.mat (eigen μ x) = secondMoment μ x := by
    rw [eigen,(axesOf μ x).col,one_smul,secondMoment]
  rw [← hh,low,← Axes.mul,tailMatrix]
  congr 1
  funext i
  split <;> simp

lemma quadratic_test {U : Matrix (I × I) K ℝ} {Q : Matrix K (I × I) ℝ}
    (ht : RankTest μ x n B δ (ε^2)) (hd : 0 < δ) (he : 0 < ε)
    (hu : Op U q) (hq : 0 ≤ q) (ho : Op Q 1) (hs : ‖Q‖^2 ≤ B*n^2)
    (hm : gramMoment μ x 4 ≤ M) :
    |⟪secondMoment μ x,U*Q⟫| ≤ ε*‖U‖ + q*(M/δ) := by
  let G := secondMoment μ x
  let H := 1-low μ x δ
  have hl : ‖low μ x δ*G*Qᵀ‖ ≤ ε := by
    rw [show G = secondMoment μ x from rfl,low_mul,← Matrix.frobenius_norm_transpose,
      Matrix.transpose_mul,Matrix.transpose_transpose,tailMatrix,Axes.symm]
    exact le_of_sq_le_sq (ht Q ho hs) he.le
  apply (test_split low_proj hu hq ho hl).trans
  apply add_le_add le_rfl
  have hg : ‖G‖^2 = gramMoment μ x 4 := lift_moment μ x
  have hh : δ*‖H‖ ≤ ‖G‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,hg,Localize.projection_norm low_proj.compl]
    exact low_loss hd
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hq
  rw [le_div_iff₀ hd,mul_assoc,mul_comm _ δ]
  exact (mul_le_mul_of_nonneg_left hh (norm_nonneg _)).trans
    (by rw [← sq,hg]; exact hm)

end Retain

end Residual

end Subthree.Frob
