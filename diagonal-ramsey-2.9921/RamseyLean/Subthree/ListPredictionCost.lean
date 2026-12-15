import Subthree.ListTilt

/-! Apply the list test to two independent draws from the same conditional distribution. -/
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

lemma adjust_sum (μ : Weights W) (x : W → Vec I) (c : ℝ) (u v : Fin n → W) :
    ∑ i, adjust μ x c u (v i) =
      c*kernel (sumVec x) u v - n*(∑ i, rowCost μ x c (v i)) := by
  simp only [adjust,sum_sub_distrib,kernel,sumVec,inner_sum,mul_sum]

lemma adjust_pair (μ : Weights W) (x : W → Vec I) (c : ℝ) (σ : Weights (Fin n → W)) :
    σ.mean (fun u => σ.mean (fun v => ∑ i, adjust μ x c u (v i))) =
      c*‖meanVec σ (sumVec x)‖^2 - n*σ.mean (fun v => ∑ i, rowCost μ x c (v i)) := by
  simp only [adjust_sum,Weights.mean_sub,Weights.mean_scale,Weights.mean_const,mean_square,
    Weights.avg_rows]

theorem prediction_cost (h : AC σ (draws n μ)) (x : W → Vec I) (c : ℝ) :
    c*‖meanVec σ (sumVec x)‖^2 - n*σ.mean (fun v => ∑ i, rowCost μ x c (v i)) ≤
      KL σ (draws n μ) + n*σ.mean (fun u => logMoment μ (adjust μ x c u)) := by
  rw [← adjust_pair]
  have he := σ.mean_mono fun u => list_gibbs h (adjust μ x c u)
  rwa [Weights.mean_add,Weights.mean_const,Weights.mean_scale] at he


end Coupling

end Subthree.Frob
