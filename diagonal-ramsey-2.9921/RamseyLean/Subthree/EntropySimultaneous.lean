import Subthree.EntropyRadical

/-! Quantitative simultaneous selection with arbitrary entropy budget and matrix size. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

open Frob Tensor Residual
open scoped Matrix.Norms.Frobenius RealInnerProductSpace
variable {I : Type} [Fintype I] {z : V → Vec I} {C : ℝ}

open _root_.Matrix Quad
variable {a b x y k : ℝ} {A P Q : Matrix I I ℝ}

theorem simultaneous (θ : Weights V) (hz : ∀ v, ‖z v‖ ≤ C)
    (ht : 0 < T) (ha : 0 < a) (hk : 0 < k) (hc : dphi a (C^2) ≤ k) :
    ∃ ρ, Density ρ θ (T*(6*C^2)) ∧ MeanStable ρ z T ∧
      Variance ρ (fun v => z v - meanVec ρ z) T⁻¹ ∧
      ∀ σ, AC σ ρ → ∀ A : Matrix I I ℝ, Op A 1 →
        T*(σ.mean (fun v => ⟪z v,A*z v⟫) - ρ.mean (fun v => ⟪z v,A*z v⟫))^2 ≤
          4*(C^2+a*‖A‖^2)*(k*KL σ ρ) := by
  classical
  obtain ⟨ρ,hρ,hmean,hvar,h⟩ :=
    (spec_support ha hk hc hz).regular (sq_nonneg _) hz θ ht
  rw [show 2*(T*(2*C^2+C^2)) = T*(6*C^2) by ring] at hρ
  refine ⟨ρ,hρ,hmean,hvar,fun σ hs A ho => ?_⟩
  have hg := (mul_le_mul_of_nonneg_left (spec_gap ha hk z ρ σ) ht.le).trans (h σ hs)
  rw [mul_left_comm, inv_mul_le_iff₀ hk] at hg
  apply (mul_le_mul_of_nonneg_left
    (rad_test (moments σ z) (moments ρ z) ha.le hz ho) ht.le).trans
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left hg (by positivity)


end Ent

end Subthree
