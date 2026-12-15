import Subthree.LowCubic

/-! Bound the large eigenvalue part by the fourth moment and the operator norm of the test. -/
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

lemma high_energy (μ : Weights W) (x : W → Vec I) (hd : 0 < δ) :
    δ * ‖Quad.features μ x x * (1-low μ x δ)ᵀ‖^2 ≤ gramMoment μ x 4 := by
  let H := 1-low μ x δ
  have hp : IsProj H := low_proj.compl
  let Y := Quad.features μ x x
  have he : ‖Yᵀ*Y‖^2 = gramMoment μ x 4 := lift_moment μ x
  have hl : δ*‖H‖ ≤ ‖Yᵀ*Y‖ := by
    apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow,he,Localize.projection_norm hp]
    exact low_loss hd
  have hm := cross_bound Y H
  rw [hp.symm,hp.square] at hm
  change δ * ‖Y*Hᵀ‖^2 ≤ _
  rw [hp.symm,← he]
  apply (mul_le_mul_of_nonneg_left hm hd.le).trans
  rw [mul_left_comm,sq]
  exact mul_le_mul_of_nonneg_left hl (norm_nonneg _)

lemma high_cubic (hn : 0 < n) (hb : 0 < b) (hd : 0 < δ)
    (hop : Op F (√(b/n))) (hm : gramMoment μ x 4 ≤ M) :
    ‖F * (Quad.features μ x x * (1-low μ x δ)ᵀ)‖^2 ≤ b*M/δ/n := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (hop _) 2).trans
  rw [mul_pow,Real.sq_sqrt (div_pos hb hn).le]
  have hh := (le_div_iff₀' hd).mpr ((high_energy μ x hd).trans hm)
  exact (mul_le_mul_of_nonneg_left hh (div_pos hb hn).le).trans_eq (by ring)

end Retain

end Residual

end Subthree.Frob
