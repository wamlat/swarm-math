import Subthree.BinaryInformation

/-! Conditional means of finite Hilbert space data and their length and energy bounds. -/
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

namespace Partition
open Observe
variable [DecidableEq W] {z w : W → W} {v : Vec I} {C d a : ℝ}

variable {G : Type} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {q p : W → G}

def average (μ : Weights W) (q : W → G) := ∑ i, μ.mass i • q i

omit [DecidableEq W] in
lemma test_average (μ : Weights W) (q : W → G) (u : G) :
    ⟪u,average μ q⟫ = μ.mean (fun i => ⟪u,q i⟫) := by
  simp only [average,inner_sum,real_inner_smul_right,Weights.mean]

omit [DecidableEq W] in
lemma norm_average (μ : Weights W) (q : W → G) :
    ‖average μ q‖ ≤ μ.mean (fun i => ‖q i‖) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg (μ.nonneg _),Weights.mean,le_refl]

def guess (μ : Weights W) (z : W → W) (q : W → G) (i : W) := average (law μ z i) q

def noise (μ : Weights W) (z : W → W) (q : W → G) (i : W) := q i - guess μ z q i

lemma known (μ : Weights W) (z : W → W) (q : W → G) : Known z (guess μ z q) := by
  intro i j h
  rw [guess,guess,law_known μ z i j h]

lemma length (μ : Weights W) (z : W → W) (h : ∀ i, ‖q i‖ ≤ A) (i : W) :
    ‖guess μ z q i‖ ≤ A := (norm_average _ _).trans ((law μ z i).mean_le h)

lemma noise_length (μ : Weights W) (z : W → W) (h : ∀ i, ‖q i‖ ≤ A) (i : W) :
    ‖noise μ z q i‖ ≤ 2*A :=
  (norm_sub_le _ _).trans ((add_le_add (h i) (length μ z h i)).trans_eq (two_mul A).symm)

lemma guess_energy (μ : Weights W) (z : W → W) (q : W → G) :
    μ.mean (fun i => ‖guess μ z q i‖^2) ≤ μ.mean (fun i => ‖q i‖^2) := by
  rw [← preserve μ z (fun i => ‖q i‖^2)]
  exact μ.mean_mono fun i => (pow_le_pow_left₀ (norm_nonneg _) (norm_average _ _) 2).trans
    (Mixed.sq_mean _ _)


end Partition

end Quad
end Subthree.Frob
