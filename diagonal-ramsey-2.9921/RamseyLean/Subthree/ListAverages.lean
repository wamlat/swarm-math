import Subthree.ConditionalInformation

/-! Factor products and average sums over independent draws. -/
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

lemma draws_prod (μ : Weights W) (n : ℕ) (f : Fin n → W → ℝ) :
    (draws n μ).mean (fun u => ∏ i, f i (u i)) = ∏ i, μ.mean (f i) := by
  unfold Weights.mean
  simp only [draws,← prod_mul_distrib]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => W) (fun i w => μ.mass w*f i w)).symm

lemma draws_exp (μ : Weights W) (n : ℕ) (f : W → ℝ) :
    (draws n μ).mean (fun u => exp (∑ i, f (u i))) =
      (μ.mean (fun w => exp (f w)))^n := by
  simp only [Real.exp_sum]
  rw [draws_prod μ n (fun _ i => exp (f i)),prod_const,card_univ,Fintype.card_fin]

lemma draws_coordinate (μ : Weights W) (f : W → ℝ) (i : Fin n) :
    (draws n μ).mean (fun u => f (u i)) = μ.mean f := by
  let g := fun j w => if j = i then f w else 1
  have hh (j : Fin n) : μ.mean (g j) = if j = i then μ.mean f else 1 := by
    by_cases h : j = i <;> simp [g,h,Weights.mean_const]
  have he := draws_prod μ n g
  simp_rw [hh] at he
  simpa [g] using he

lemma draws_sum (μ : Weights W) (n : ℕ) (f : W → ℝ) :
    (draws n μ).mean (fun u => ∑ i, f (u i)) = n*μ.mean f := by
  rw [← Residual.Flat.sum_mean (draws n μ) (fun u i => f (u i))]
  simp only [draws_coordinate,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]


end Coupling

end Subthree.Frob
