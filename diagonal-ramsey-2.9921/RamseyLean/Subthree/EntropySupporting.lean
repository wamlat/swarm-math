import Subthree.EntropyMaximum

/-! Bounded supporting linear forms yield continuity of the potential without differentiating eigenvalues. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset
open scoped Topology

namespace Ent
variable {V : Type} [Fintype V] {μ ν ρ σ θ : Weights V}
  {T B : ℝ} {f g : V → ℝ} {Ψ : Weights V → ℝ} {G : Weights V → V → ℝ}

structure Supports (Ψ : Weights V → ℝ) (G : Weights V → V → ℝ) (B : ℝ) : Prop where
  bound : ∀ ρ i, |G ρ i| ≤ B
  tangent : ∀ ρ σ, σ.mean (G ρ) - ρ.mean (G ρ) ≤ Ψ σ - Ψ ρ

lemma Supports.change (h : Supports Ψ G B) (ρ σ : Weights V) :
    Ψ ρ - Ψ σ ≤ ∑ i, |ρ.mass i-σ.mass i| * B := by
  have ht : Ψ ρ - Ψ σ ≤ ρ.mean (G ρ) - σ.mean (G ρ) := by
    linarith only [h.tangent ρ σ]
  apply ht.trans
  unfold Weights.mean
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro i _
  rw [← sub_mul]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h.bound ρ i) (abs_nonneg _)

lemma Supports.continuous (h : Supports Ψ G B) : Continuous Ψ := by
  rw [continuous_iff_continuousAt]
  intro ρ
  let q := fun σ : Weights V => ∑ i, |σ.mass i-ρ.mass i| * B
  have hq : Continuous q := continuous_finsetSum _ fun i _ =>
    ((Weights.continuous_mass i).sub continuous_const).abs.mul continuous_const
  have hz : q ρ = 0 := by simp [q]
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε he
  filter_upwards [hq.continuousAt.eventually (gt_mem_nhds (hz.trans_lt he))] with σ hs
  rw [Real.dist_eq]
  apply lt_of_le_of_lt _ hs
  rw [abs_le]
  constructor
  · have ht := h.change ρ σ
    simp_rw [abs_sub_comm (ρ.mass _)] at ht
    unfold q
    linarith only [ht]
  exact h.change σ ρ


end Ent

end Subthree
