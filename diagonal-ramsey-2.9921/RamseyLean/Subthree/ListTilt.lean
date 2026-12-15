import Subthree.ListGibbs

/-! Normalize first at a single observed row and then average over the independent source list. -/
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

def sumVec (x : W → Vec I) (u : Fin n → W) := ∑ i, x (u i)

def rowCost (μ : Weights W) (x : W → Vec I) (c : ℝ) (w : W) :=
  logMoment μ (fun i => c*⟪x i,x w⟫)

def adjust (μ : Weights W) (x : W → Vec I) (c : ℝ) (u : Fin n → W) (w : W) :=
  c*⟪sumVec x u,x w⟫ - n*rowCost μ x c w

lemma adjust_exp (μ : Weights W) (x : W → Vec I) (c : ℝ) (n : ℕ) (w : W) :
    (draws n μ).mean (fun u => exp (adjust μ x c u w)) = 1 := by
  unfold adjust sumVec rowCost
  simp only [sum_inner,mul_sum,Real.exp_sub,Real.exp_nat_mul,moment_eq,div_eq_mul_inv,
    Weights.mean_right]
  rw [draws_exp μ n (fun i => c*⟪x i,x w⟫)]
  exact mul_inv_cancel₀ (pow_pos (moment_pos μ (fun i => c*⟪x i,x w⟫)) n).ne'

lemma adjust_average (μ : Weights W) (x : W → Vec I) (c : ℝ) (n : ℕ) :
    (draws n μ).mean (fun u => logMoment μ (adjust μ x c u)) ≤ 0 := by
  apply (log_mean_upper (draws n μ) μ (adjust μ x c)).trans_eq
  rw [Weights.mean_comm]
  simp only [adjust_exp,Weights.mean_const,Real.log_one]

lemma row_cost (μ : Weights W) (x : W → Vec I) (c : ℝ) :
    μ.mean (rowCost μ x c) ≤ log (μ.avg fun i j => exp (c*kernel x i j)) := by
  rw [Weights.avg_columns]
  exact log_mean_upper μ μ (fun w i => c*⟪x i,x w⟫)


end Coupling

end Subthree.Frob
