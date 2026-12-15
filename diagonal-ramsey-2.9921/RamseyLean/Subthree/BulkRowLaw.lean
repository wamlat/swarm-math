import Subthree.BulkCost

/-! Normalize the bounded row weight and record the exact change in log density. -/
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

lemma weighted_law (hs : Ent.Density σ μ h) (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1)
    (ha : 0 < a) (hm : a ≤ σ.mean f) :
    ∃ ρ, Ent.DensityLaw σ ρ f ∧ Ent.Density ρ μ (log a⁻¹+h) := by
  have hu := σ.mean_le fun i => (hf i).2
  have h' := hm.trans hu
  obtain ⟨ρ,hρ⟩ := Ent.densityLaw σ (fun i => (hf i).1)
  refine ⟨ρ,hρ,Averaging.joint_density ?_ hs⟩
  refine ⟨Real.log_nonneg (by rw [inv_eq_one_div]; exact (one_le_div ha).2 h'),?_⟩
  intro i
  rw [Real.exp_log (by positivity),le_inv_mul_iff₀ ha,mul_comm]
  exact (mul_le_mul_of_nonneg_left hm (ρ.nonneg _)).trans ((hρ.masses _).symm.trans_le
    (mul_le_of_le_one_right (σ.nonneg _) (hf i).2))

lemma cost_nonneg (hp : Weighted.Input μ ν L n r p δ c) (hh : 0 ≤ h)
    (hd : 0 ≤ D) (hm : 0 ≤ M) (C : ℝ) :
    0 ≤ cost p δ c h D M C := by
  have hx := (Ent.from_input hp).pos
  have ht := hp.tests.positive
  have hb := bill_nonneg hh C
  have hl := Pietsch.loss_pos
  unfold cost Signs.jointCost Pietsch.price Pietsch.budget
  positivity


end Bulk

end Subthree
