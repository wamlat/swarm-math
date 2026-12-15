import Subthree.ScaledNoise

/-! Every bounded vector array splits into a prediction at information cost proportional to η times the power and a subgaussian residual. -/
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

variable {m k : ℕ} {η : ℝ}

def constant (η A : ℝ) := 1 + (2*A)^2 + factor/η

lemma Best.directions (h : Best μ x (η*m) z) (he : 0 < η) (hm : 0 < m)
    (A : ℝ) (v : Vec I) (s : ℕ) :
    μ.mean (fun i => ⟪scaleUp m (noise μ z x) i,v⟫^(2*s)) ≤
      (constant η A * s * ‖v‖^2 / √(m:ℝ))^s := by
  have h₁ : 0 < (m:ℝ) := by exact_mod_cast hm
  have h₂ := factor_pos
  rw [scale_power]
  apply (mul_le_mul_of_nonneg_left (h.moments (by positivity) v s)
    (by positivity : 0 ≤ (√(m:ℝ))^s)).trans
  rw [← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  calc
    _ = factor/η * s * ‖v‖^2 / √(m:ℝ) := by
      field_simp
      rw [Real.sq_sqrt h₁.le]
      ring
    _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (Nat.cast_nonneg _))
        (sq_nonneg _)) (Real.sqrt_nonneg _)

theorem residual (μ : Weights W) (hx : ∀ i, ‖x i‖ ≤ A)
    (hs : Occupies x m k) (he : 0 < η) (hm : 0 < m) :
    ∃ z, info μ z ≤ η*m*A^2 ∧
      SG μ (scaleUp m (noise μ z x)) m k (constant η A) := by
  obtain ⟨z,hz⟩ := best μ x (η*m)
  have h₁ : 0 < (m:ℝ) := by exact_mod_cast hm
  have h₂ := factor_pos
  have hu : 1 ≤ constant η A := by
    unfold constant
    exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (by positivity))
  refine ⟨z,hz.budget (by positivity) hx,hm,hu,noise_support μ z hs,fun i => ?_,
    hz.directions he hm A⟩
  rw [scale_length,mul_comm]
  apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (pow_le_pow_left₀ (norm_nonneg _) (noise_length μ z hx i) 2).trans
  unfold constant
  exact le_trans (le_add_of_nonneg_left zero_le_one) (le_add_of_nonneg_right (by positivity))


end Partition

end Quad
end Subthree.Frob
