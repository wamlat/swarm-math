import Subthree.BalancedFactors

/-! Transfer the trace factorization to the original probability spaces, requiring equality only on positive masses. -/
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

def values (μ : Weights W) (M : Matrix W I ℝ) (i : W) : Vec I :=
  Tensor.vec (functions μ M i)

lemma values_cost (μ : Weights W) (M : Matrix W I ℝ) :
    μ.mean (fun w => ‖values μ M w‖^2) ≤ ‖M‖^2 := by
  simp only [squares]
  exact functions_energy μ M

lemma values_inner {M : Matrix W I ℝ} {N : Matrix V I ℝ}
    (he : encode μ ν T = M*Nᵀ)
    {i : W} {y : V} (hi : 0 < μ.mass i) (hy : 0 < ν.mass y) :
    ⟪values μ M i,values ν N y⟫ = T i y := by
  have ha := congrArg (fun A : Matrix W V ℝ => A i y) he
  simp only [encode,Matrix.of_apply,Matrix.mul_apply,Matrix.transpose_apply] at ha
  simp only [entries,values,Tensor.vec,Matrix.of_apply,functions,div_mul_div_comm,← sum_div]
  rw [div_eq_iff (by positivity),mul_comm (T i y)]
  exact ha.symm

theorem weighted_factors (μ : Weights W) (ν : Weights V) (T : W → V → ℝ) :
    ∃ x : W → Vec V, ∃ y : V → Vec V,
      (∀ i j, 0 < μ.mass i → 0 < ν.mass j → ⟪x i,y j⟫ = T i j) ∧
        μ.mean (fun i => ‖x i‖^2) ≤ nuclear (encode μ ν T) ∧
        ν.mean (fun j => ‖y j‖^2) ≤ nuclear (encode μ ν T) := by
  obtain ⟨M,N,he,h₁,h₂⟩ := balanced_factors (encode μ ν T)
  exact ⟨values μ M,values ν N,fun _ _ hi hj => values_inner he hi hj,
    (values_cost μ M).trans h₁,(values_cost ν N).trans h₂⟩

lemma agree (μ : Weights W) {f g : W → ℝ} (h : ∀ i, 0 < μ.mass i → f i = g i) :
    μ.mean f = μ.mean g := by
  apply sum_congr rfl
  intro i _
  rcases (μ.nonneg i).eq_or_lt with hz|hp
  · rw [← hz,zero_mul,zero_mul]
  rw [h i hp]


end Residual

end Subthree.Frob
