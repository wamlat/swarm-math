import Subthree.RepeatedAction

/-! A positive mean inner product against an energy bounded array forces a linear lower bound on mean output energy. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

lemma mean_inner (μ : Weights W) (x w : W → Vec I) :
    μ.mean (fun i => ⟪x i,w i⟫) = ⟪analysis μ x,analysis μ w⟫ := by
  simp only [Weights.mean,entries]
  simp only [inner_entries,analysis,rows,Matrix.of_apply,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_mul_mul_comm (√(μ.mass i)),Real.mul_self_sqrt (μ.nonneg _)]

lemma mean_cs (μ : Weights W) (x w : W → Vec I) :
    μ.mean (fun i => ⟪x i,w i⟫)^2 ≤
      μ.mean (fun i => ‖x i‖^2) * μ.mean (fun i => ‖w i‖^2) := by
  have hh := pow_le_pow_left₀ (norm_nonneg _)
    (norm_inner_le_norm (𝕜 := ℝ) (analysis μ x) (analysis μ w)) 2
  rwa [Real.norm_eq_abs,sq_abs,← mean_inner,mul_pow,analysis_norm,analysis_norm] at hh

lemma energy_lower (hx : Bounds μ x n D) (hξ : 0 < ξ)
    (hc : n*ξ < μ.mean (fun i => ⟪x i,w i⟫)) :
    n*(ξ^2/D) < μ.mean (fun i => ‖w i‖^2) := by
  have hd := hx.pos
  have hn := hx.power
  have hb := (mean_cs μ x w).trans
    (mul_le_mul_of_nonneg_right hx.energy (μ.mean_nonneg fun _ => sq_nonneg _))
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ D*n by positivity)
  rw [show D*n*(n*(ξ^2/D)) = (n*ξ)^2 by field_simp]
  exact (pow_lt_pow_left₀ hc (mul_pos hn hξ).le (by decide)).trans_le hb

end Localize

end Residual

end Subthree.Frob
