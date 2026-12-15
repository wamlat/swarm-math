import Subthree.DefectSize

/-! Isolate the constant and linear terms in the integrated exponential. The operator bound controls the constant in both orientations. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Quad
open Overlaps Tensor

variable {V W : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {x : W → Vec I} {n A B K ε t r : ℝ}

variable {R : W → V → ℝ} {f : V → ℝ}

lemma constant_term {p : ℝ} (hp : 0 ≤ p) (hop : Weighted.Op μ ν R p)
    (hf : ∀ y, |f y| ≤ 1) :
    -√p ≤ μ.mean (fun i => ν.mean (fun y => R i y * f y)) := by
  let c := Ent.action ν R f
  have he : (μ.mean c)^2 ≤ p := by
    apply (Mixed.sq_mean μ c).trans
    apply (hop f).trans
    apply mul_le_of_le_one_right hp
    exact ν.mean_le fun i => by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hf i)
  have hu : |μ.mean c| ≤ √p := Real.le_sqrt_of_sq_le (by rwa [sq_abs])
  exact (neg_le_neg hu).trans (neg_abs_le _)

def statistic (μ : Weights W) (ν : Weights V) (R : W → V → ℝ)
    (x : W → Vec I) (M : V → Matrix I I ℝ) (f : V → ℝ) :=
  μ.mean (fun i => ν.mean (fun y => R i y * (f y * ⟪x i,M y*x i⟫)))

lemma exp_split (μ : Weights W) (ν : Weights V) (R : W → V → ℝ)
    (x : W → Vec I) (M : V → Matrix I I ℝ) (f : V → ℝ) (t : ℝ) :
    μ.mean (fun i => ν.mean (fun y => R i y * (f y * exp (t * ⟪x i,M y*x i⟫)))) =
      μ.mean (fun i => ν.mean (fun y => R i y * f y)) + t * statistic μ ν R x M f +
      μ.mean (fun i => ν.mean (fun y => R i y * (f y * Poisson.φ (t*⟪x i,M y*x i⟫)))) := by
  simp only [statistic,← Weights.mean_scale,← Weights.mean_add]
  exact congrArg μ.mean (funext fun i => congrArg ν.mean (funext fun y => by
    unfold Poisson.φ; ring))

lemma Fit.lower {p : ℝ} (h : Fit μ x n A B) (ha : 1 ≤ A) (hp : 0 ≤ p)
    (hop : Weighted.Op μ ν R p) {M : V → Matrix I I ℝ}
    (hk : 0 ≤ K) (hm : ∀ y, ‖M y‖ ≤ K) (hf : ∀ y, |f y| ≤ 1) (ht : 0 ≤ t) :
    -√p + t * statistic μ ν R x M f + -(Poisson.φ (t*(K*A^2))) * defect μ ν R x ≤
      μ.mean (fun i => ν.mean (fun y => R i y * (f y * exp (t*⟪x i,M y*x i⟫)))) := by
  rw [exp_split]
  exact add_le_add (add_le_add (constant_term hp hop hf) le_rfl) (h.tail ha ν R hk hm hf ht)

end Quad
end Subthree.Frob
