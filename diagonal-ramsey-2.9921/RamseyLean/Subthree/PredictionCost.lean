import Subthree.PredictRay

/-! Projection contracts the response error. A small predictable part of the response then controls every dominated ray. -/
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

open Ent.Normal
variable [DecidableEq I] {P Q : Matrix I I ℝ} {v : Vec I} {c d : ℝ} {k m : ℕ}

namespace Partition
open Observe
variable {M T : W → Matrix I I ℝ} {z : W → W} {η : ℝ}

variable [DecidableEq W]
variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G]

lemma guess_sub (μ : Weights W) (z : W → W) (f g : W → G) (i : W) :
    guess μ z (fun j => f j - g j) i = guess μ z f i - guess μ z g i := by
  simp only [guess,average,smul_sub,sum_sub_distrib]

lemma compare (μ : Weights W) (z : W → W) (f g : W → G) (ht : 0 ≤ t)
    (hf : energy μ f z ≤ t^2) (hg : μ.mean (fun i => ‖f i - g i‖^2) ≤ t^2) :
    μ.mean (fun i => ‖guess μ z g i‖) ≤ 2*t := by
  have hu := (guess_energy μ z (fun i => f i - g i)).trans hg
  have h₁ : μ.mean (fun i => ‖guess μ z f i‖) ≤ t :=
    le_of_sq_le_sq ((Mixed.sq_mean _ _).trans hf) ht
  have h₂ : μ.mean (fun i => ‖guess μ z (fun j => f j - g j) i‖) ≤ t :=
    le_of_sq_le_sq ((Mixed.sq_mean _ _).trans hu) ht
  rw [two_mul]
  apply le_trans _ (add_le_add h₁ h₂)
  rw [← Weights.mean_add]
  refine μ.mean_mono fun i => ?_
  rw [guess_sub,norm_sub_rev,add_comm]
  exact norm_le_norm_sub_add _ _

theorem small_ray (h : Cap μ M T m k c (t^2)) (ht : 0 ≤ t)
    (hx : ∀ i, (T i - dyad (x i)).PosSemidef) (he : (energy μ M z)^2 ≤ t^4) :
    energy μ x z ≤ 2*t := by
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul] at he
  exact (predicted_ray μ z hx).trans (compare μ z M T ht (le_of_sq_le_sq he (sq_nonneg _)) h.err)


end Partition

end Quad
end Subthree.Frob
