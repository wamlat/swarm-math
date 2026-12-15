import Subthree.PosteriorPairing

/-! An independent list has an exact second moment and costs at most a linear term plus its squared drift. -/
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

lemma draws_cons_mean (μ : Weights W) (F : (Fin (n+1) → W) → ℝ) :
    (draws (n+1) μ).mean F =
      (draws n μ).mean (fun u => μ.mean (fun i => F (Observe.cons i u))) := by
  unfold Weights.mean
  rw [sum_tuples]
  simp only [draws_cons,mul_sum,mul_assoc]

omit [Fintype W] [Fintype I] in
lemma sumVec_cons (x : W → Vec I) (i : W) (u : Fin n → W) :
    sumVec x (Observe.cons i u) = x i+sumVec x u := by
  rw [sumVec,Fin.sum_univ_succ]
  simp only [Observe.cons,Fin.cons_zero,Fin.cons_succ,sumVec]

lemma sumVec_pair (μ : Weights W) (x : W → Vec I) (n : ℕ) :
    (draws n μ).mean (fun u => μ.mean fun i => ⟪x i,sumVec x u⟫) =
      n*‖meanVec μ x‖^2 := by
  rw [Weights.mean_comm,mean_square,Weights.avg_rows,← Weights.mean_scale]
  apply congrArg μ.mean
  funext i
  simp only [sumVec,inner_sum]
  exact draws_sum μ n (kernel x i)

lemma list_energy (μ : Weights W) (x : W → Vec I) (n : ℕ) :
    energy (draws n μ) (sumVec x) = n*energy μ x + (n:ℝ)*(n-1)*‖meanVec μ x‖^2 := by
  induction n with
  | zero => simp [energy,sumVec,Weights.mean_const]
  | succ n ih =>
    unfold energy at ih ⊢
    rw [draws_cons_mean]
    simp only [sumVec_cons,norm_add_sq_real,Weights.mean_add,
      Weights.mean_const,Weights.mean_scale,sumVec_pair,ih,Nat.cast_succ]
    ring


end Coupling

end Subthree.Frob
