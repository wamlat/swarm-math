import Subthree.ListPredictionCost

/-! The information bound for predicting a sum, with the exact logarithmic moment term. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

namespace Coupling
open Overlaps Tensor
variable {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {a b c d t s ℓ r : ℝ}
  {p q : I → ℝ} {f g : J → ℝ}
  {M R S X Y Z : Matrix W W ℝ} {u v : Vec W}

open Ent Observe
variable {x y : W → Vec I} {f : W → ℝ} {n m : ℕ}

variable {σ : Weights (Fin n → W)} {R₀ : Matrix (Fin n → W) (Fin n → W) ℝ}
  {C : ℝ}

def predicted (h : Balanced μ R) (x : W → Vec I) (i : W) := meanVec (posterior h i) x

def energy (μ : Weights W) (x : W → Vec I) := μ.mean fun i => ‖x i‖^2

theorem sum_information (h : Balanced (draws n μ) R₀) (x : W → Vec I) (c : ℝ) :
    c*energy (draws n μ) (predicted h (sumVec x)) ≤
      information (draws n μ) R₀ + n^2*log (μ.avg fun i j => exp (c*kernel x i j)) := by
  have he := (draws n μ).mean_mono fun i => prediction_cost (posterior_ac h i) x c
  rw [Weights.mean_sub,Weights.mean_add,Weights.mean_scale,Weights.mean_scale,
    Weights.mean_scale,posterior_mean h,posterior_mean h,posterior_kl h,
    draws_sum μ n (rowCost μ x c)] at he
  have ht := mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n)
    (adjust_average μ x c n)
  have hh := mul_le_mul_of_nonneg_left (row_cost μ x c) (sq_nonneg (n:ℝ))
  unfold energy predicted
  linarith only [he,ht,hh]


end Coupling

end Subthree.Frob
