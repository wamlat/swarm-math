import Subthree.ListAverages

/-! Use one normalized exponential test on an entire list of independent draws. -/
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

def logMoment (μ : Weights W) (f : W → ℝ) := log (μ.mean fun w => exp (f w))

lemma moment_pos (μ : Weights W) (f : W → ℝ) : 0 < μ.mean (fun w => exp (f w)) :=
  (exp_pos _).trans_le (exp_mean μ f)

lemma moment_eq (μ : Weights W) (f : W → ℝ) :
    exp (logMoment μ f) = μ.mean (fun w => exp (f w)) :=
  Real.exp_log (moment_pos μ f)

lemma moment_le (μ : Weights W) (f : W → ℝ) :
    logMoment μ f ≤ μ.mean (fun w => exp (f w))-1 :=
  Real.log_le_sub_one_of_pos (moment_pos μ f)

lemma log_mean_upper (μ : Weights W) (ν : Weights V) (F : W → V → ℝ) :
    μ.mean (fun i => logMoment ν (F i)) ≤
      log (μ.mean fun i => ν.mean fun j => exp (F i j)) := by
  have he := exp_mean μ (fun i => logMoment ν (F i))
  simp only [moment_eq] at he
  exact (Real.le_log_iff_exp_le ((exp_pos _).trans_le he)).mpr he

lemma list_gibbs {σ : Weights (Fin n → W)} (h : AC σ (draws n μ)) (f : W → ℝ) :
    σ.mean (fun u => ∑ i, f (u i)) ≤ KL σ (draws n μ)+n*logMoment μ f := by
  have ht : (draws n μ).mean (fun u => exp ((∑ i, f (u i))-n*logMoment μ f)) = 1 := by
    simp only [Real.exp_sub,div_eq_mul_inv,Weights.mean_right,draws_exp,
      Real.exp_nat_mul,moment_eq,mul_inv_cancel₀ (pow_pos (moment_pos μ f) n).ne']
  have he := gibbs h (fun u => (∑ i, f (u i))-n*logMoment μ f)
  rw [ht,Weights.mean_sub,Weights.mean_const,add_sub_cancel_right] at he
  exact sub_le_iff_le_add.mp he


end Coupling

end Subthree.Frob
