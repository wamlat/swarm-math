import Subthree.BulkRowLaw

/-! A cosine test with independent nonnegative row and column multipliers. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Tensor Residual
open scoped Topology Matrix.Norms.Frobenius RealInnerProductSpace

namespace Bulk
open _root_.Matrix Rates
variable {I W V : Type} [Fintype I] [Fintype W] [Fintype V]
  {μ σ ρ : Weights W} {ν : Weights V} {L : W → V → ℝ}
  {b c C D M t a h K r : ℝ} {u : W → Vec I} {q : V → Vec I}
  {f : W → ℝ} {g : V → ℝ}

variable {p δ n : ℝ} {γ : Weights V}

theorem weighted_cost (hp : Weighted.Input μ ν L n r p δ c) (hs : Ent.Density σ μ h)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (ha : 0 < a) (hw : a ≤ σ.mean f)
    (hg : ∀ y, g y ∈ Set.Icc (0:ℝ) D) (hd : 0 ≤ D) (hm : ν.mean g ≤ M)
    (hu : ∀ i, ‖u i‖ ≤ C) (hq : ∀ y, ‖q y‖ ≤ 1) :
    -(cost p δ c (log a⁻¹+h) D M C) ≤
      ν.mean (fun y => g y * σ.mean (fun i => f i * (L i y * (1 - cos ⟪u i,q y⟫)))) := by
  obtain ⟨ρ,hρ,hd'⟩ := weighted_law hs hf ha hw
  have hm' : 0 ≤ M := (ν.mean_nonneg fun y => (hg y).1).trans hm
  have h0 := cost_nonneg hp hd'.nn hd hm' C
  have hc := cost_bound hp hd' hg hd hm hu hq
  have h1 := σ.mean_le fun i => (hf i).2
  have e (y) : g y * σ.mean (fun i => f i * (L i y * (1 - cos ⟪u i,q y⟫))) =
      σ.mean f * (g y * ρ.mean (fun i => L i y * (1 - cos ⟪u i,q y⟫))) := by
    rw [hρ.test,mul_left_comm]
  simp_rw [e]
  rw [Weights.mean_scale]
  apply le_trans _ (mul_le_mul_of_nonneg_left hc (ha.le.trans hw))
  rw [mul_neg,neg_le_neg_iff]
  exact mul_le_of_le_one_left h0 h1


end Bulk

end Subthree
