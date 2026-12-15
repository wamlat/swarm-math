import Subthree.MaskedAnalysis

/-! The masked third tensor has the same norm as the rectangular product of the first two feature matrices. -/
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

lemma cube_norm {H : Type} [Fintype H] [DecidableEq H] (hc : Fintype.card H = 3)
    (μ : Weights W) (x : W → Vec I) (f : W → ℝ) :
    ‖moment μ (fun w => word fun _ : H => x w) f‖ =
      ‖masked μ x f * Quad.features μ x x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),moment_square,← lift_analysis,masked_cross]
  congr 1
  funext i j
  rw [lift_kernel,kernel,word_power,hc,kernel]
  ring

lemma cube_test [DecidableEq W] [DecidableEq I]
    (hp : Prior μ x n d b a C) {f : W → ℝ} (hf : ∀ i, |f i| ≤ M)
    (hm : 0 < M) (hd : 0 < δ) {ρ : ℝ} (hr : 0 ≤ ρ) (he : 0 < ε)
    (ht : Band.RankTest μ x n (d/b) δ ρ)
    (hl : M^2*d*(M^2*b)*ρ ≤ (ε/2)^4)
    (hu : M^2*b*Weighted.momentBound a C 4/δ/n < (ε/2)^2) :
    ‖masked μ x f * Quad.features μ x x‖ < ε := by
  have hmb := mul_pos (pow_pos hm 2) hp.cost
  rw [← mul_div_mul_left d b (pow_ne_zero 2 hm.ne')] at ht
  exact cubic_small hp.power hmb hd hr he ht (masked_op hp hf) (masked_norm hp hf)
    (higher_prior hp 4) hl hu

end Retain

end Residual

end Subthree.Frob
