import Subthree.PowerPenalty
import Subthree.PowerRatio

/-! Sum the estimates for all orders by absolute convergence of the real exponential series. -/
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

open Subthree.Poisson

lemma series_mean (μ : Weights W) {F : W → ℕ → ℝ} {g : W → ℝ}
    (h : ∀ i, HasSum (F i) (g i)) :
    HasSum (fun j => μ.mean (fun i => F i j)) (μ.mean g) :=
  hasSum_sum (s := Finset.univ) fun i _ => (h i).mul_left (μ.mass i)

lemma series_tail (μ : Weights W) (ν : Weights V) (R : W → V → ℝ)
    (f : V → ℝ) (z : W → V → ℝ) (t : ℝ) :
    HasSum (fun j : ℕ => t^(j+2)/((j+2).factorial:ℝ) *
        μ.mean (fun i => ν.mean (fun y => R i y * (f y * (z i y)^(j+2)))))
      (μ.mean (fun i => ν.mean (fun y => R i y * (f y * φ (t*z i y))))) := by
  have hu := series_mean μ fun i => series_mean ν fun y =>
    ((phi_series (t*z i y)).mul_left (f y)).mul_left (R i y)
  convert hu using 1
  funext j
  simp only [← Weights.mean_scale]
  exact congrArg μ.mean (funext fun i => congrArg ν.mean (funext fun y => by
    rw [mul_pow]
    ring))

lemma Fit.tail (h : Fit μ x n A B) (ha : 1 ≤ A) (ν : Weights V)
    (R : W → V → ℝ) {M : V → Matrix I I ℝ}
    (hk : 0 ≤ K) (hm : ∀ y, ‖M y‖ ≤ K) (hf : ∀ y, |f y| ≤ 1) (ht : 0 ≤ t) :
    -(φ (t*(K*A^2))) * defect μ ν R x ≤
      μ.mean (fun i => ν.mean (fun y => R i y * (f y * φ (t*⟪x i,M y*x i⟫)))) := by
  apply hasSum_le _ ((phi_series (t*(K*A^2))).neg.mul_right (defect μ ν R x))
    (series_tail μ ν R f (fun i y => ⟪x i,M y*x i⟫) t)
  intro j
  have he := h.penalty ha ν R (Nat.le_add_left 2 j) hk hm hf
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity))
  rw [mul_pow]
  exact le_of_eq (by ring)

end Quad
end Subthree.Frob
