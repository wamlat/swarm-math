import Subthree.PowerCuts

/-! A bound on the remaining operator norm controls the error of every test in the budget. -/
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

lemma removed_test {T : Matrix I J ℝ} (hy : Op Y 1)
    (hx : Op (X-T) (a/n)) (hn : 0 < n) (ha : 0 < a) (hb : 0 ≤ b)
    (hh : ‖Y‖^2 ≤ b*n^2) : ‖X*Y‖ ≤ ‖T‖ + a*√b := by
  have h₁ : ‖Y‖ ≤ √b*n := by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [mul_pow,Real.sq_sqrt hb]
  have h₂ : ‖(X-T)*Y‖ ≤ a*√b :=
    ((hx Y).trans (mul_le_mul_of_nonneg_left h₁ (div_pos ha hn).le)).trans_eq (by field_simp)
  have he : X*Y = T*Y + (X-T)*Y := by rw [Matrix.sub_mul]; abel
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add ((Op.right hy zero_le_one T).trans_eq (one_mul _)) h₂)

end Retain

end Residual

end Subthree.Frob
