import Subthree.RecoveryDistance

/-! A fixed cutoff preserves a positive fraction of the mean squared adjoint output. -/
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

namespace Localize
variable {d q B M ξ ε δ η₁ D : ℝ}
  {P : Matrix I I ℝ} {Q : Matrix J J ℝ}

variable {K₁ : ℝ} {z : W → Vec K} {w : W → Vec I}

variable {A : K → Matrix J I ℝ}

open Ent.Normal
variable {τ : ℝ}

open Quad (vectorize vectorize_norm)
variable {U : Matrix J J ℝ} {X Y : Matrix I I ℝ}

lemma high_cutoff (K₁ B : ℝ) (hξ : 0 < ξ) :
    ∃ τ : ℝ, 0 < τ ∧ 2*K₁^4*B ≤ τ*(ξ/2) := by
  obtain ⟨τ,ht⟩ := exists_gt (max 0 (2*K₁^4*B/(ξ/2)))
  obtain ⟨hp,hu⟩ := max_lt_iff.mp ht
  exact ⟨τ,hp,(div_le_iff₀ (half_pos hξ)).mp hu.le⟩

theorem SplitBounds.retain_cap (h : SplitBounds A n D K₁) (hn : 0 < n)
    (ht : 0 < τ) (hc : 2*K₁^4*B ≤ τ*(ξ/2))
    (hh : sixth μ A x ≤ B*n) (hs : n*ξ < recovery μ A x) :
    ∃ U : W → Matrix J J ℝ, (∀ i, Capped (U i) (output A (x i)) τ) ∧
      n*(ξ/4) < μ.mean (fun i => ‖pull A (U i)‖^2) := by
  choose U hu he using fun i => cap_gram (applyAll A (x i)) ht
  refine ⟨U,hu,?_⟩
  have hl : τ*μ.mean (fun i => ‖output A (x i) - U i‖^2) ≤ B*n := by
    rw [← Weights.mean_scale]
    exact (μ.mean_mono he).trans hh
  have hk : 2*K₁^4*μ.mean (fun i => ‖output A (x i) - U i‖^2) ≤ n*ξ/2 := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 2*K₁^4 by positivity),
      mul_le_mul_of_nonneg_right hc hn.le]
  have hf := μ.mean_mono fun i => h.recovery_distance (output A (x i)) (U i)
  rw [Weights.mean_add,Weights.mean_scale,Weights.mean_scale,← recovery_eq] at hf
  linarith only [hf,hk,hs]

end Localize

end Residual

end Subthree.Frob
