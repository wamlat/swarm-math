import Subthree.ResponseTable

/-! The exact distance from the transported square to a negative sum of generators is the finite response approximation error. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {x y : W → Vec I} {n m k : ℕ} {K₁ K₂ C D : ℝ}

open Subthree.Frob.Quad.Partition Ent.Normal
variable {ν : Weights V} {R : W → V → ℝ}

omit [Fintype I] in
lemma encode_features (μ : Weights W) (ν : Weights V) (R : W → V → ℝ) (y : V → Vec I) :
    encode μ ν R * features ν y y = -display μ (answer ν (Weighted.flip R) y) := by
  ext i j
  rw [Matrix.mul_apply,Matrix.neg_apply,display_entry,answer,Matrix.neg_apply,cov_entry,
    mul_neg,neg_neg,Weights.mean,mul_sum]
  refine sum_congr rfl fun w _ => ?_
  rw [feature_entry,encode,Matrix.of_apply,Weighted.flip]
  have he := Real.sq_sqrt (ν.nonneg w)
  linear_combination (√(μ.mass i) * R i w * y w j.1 () * y w j.2 ()) * he

variable [DecidableEq I]

lemma display_sum (μ : Weights W) (M : W → Matrix I I ℝ) {l : ℕ}
    (u : Fin l → W → Vec I) :
    dist (-display μ M) (-(∑ j, display μ (fun i => dyad (u j i)))) ^ 2 =
      μ.mean (fun i => ‖M i - ∑ j, dyad (u j i)‖^2) := by
  rw [dist_neg_neg,dist_eq_norm_sub,← map_sum,← map_sub,display_norm]
  simp only [Pi.sub_apply,Finset.sum_apply]

theorem error_formula (μ : Weights W) (ν : Weights V) (R : W → V → ℝ)
    (hn : 0 < n) (y : V → Vec I) {l : ℕ} (u : Fin l → W → Vec I) :
    dist (encode μ ν R * ((√(n:ℝ))⁻¹ • features ν (scaleUp n y) (scaleUp n y)))
      (-(∑ j, (√(n:ℝ))⁻¹ • features μ (scaleUp n (u j)) (scaleUp n (u j)))) ^ 2 =
      μ.mean (fun i => ‖answer ν (Weighted.flip R) y i - ∑ j, dyad (u j i)‖^2) := by
  simp only [scaled_features _ _ hn]
  rw [display_features,encode_features,display_sum]

end Quad
end Subthree.Frob
