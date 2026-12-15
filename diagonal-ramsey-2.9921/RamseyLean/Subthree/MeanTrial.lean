import Subthree.MeanBill

/-! Separate the mean length contribution from the uniform error terms. -/
noncomputable section
namespace Subthree.Ent.Normal
open Overlaps Real Finset Filter
open _root_.Matrix Frob Frob.Tensor
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
variable {I : Type} [Fintype I] [DecidableEq I]
  {W V : Type} [Fintype W] [Fintype V]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {b t : ℝ}
  {x : W → Vec I} {A K n B ε c δ D H p : ℝ}

theorem mean_joint_bound (h : ProductBound μ ν L b) (hx : Quad.Fit μ x n A B) (hm : μ.mean (fun i => ‖x i‖^2) ≤ c)
    {S : V → Shape I} (hs : ∀ y, (S y).Safe K ε) (ht : 0 ≤ t) (he : 0 < ε)
    {k : V → ℝ} (hk : ∀ y, k y = 0 ∨ k y = 1) :
    μ.mean (fun i => ν.mean (fun y => L i y * (k y * exp (t * (S y).form (x i))))) ≤
      b * (1 + ν.mean k * meanBudget K ε t A c ‖Quad.momentMatrix μ x‖) := by
  refine (joint h x S ht hk).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) h.pos.le)
  rw [μ.mean_comm ν (fun i y => k y * (S y).bill t (x i)),← Weights.mean_right]
  apply ν.mean_mono
  intro y
  rw [Weights.mean_scale]
  exact mul_le_mul_of_nonneg_left (bill_mean_precise hx (hs y) ht he hm)
    (by rcases hk y with h|h <;> simp [h])

lemma mean_trial {p : ℝ} (hp : 0 ≤ p) (hop : Weighted.Op μ ν L p)
    (h : ProductBound μ ν L b) (hx : Quad.Fit μ x n A B) (hm : μ.mean (fun i => ‖x i‖^2) ≤ c) (ha : 1 ≤ A)
    {S : V → Shape I} (hk : 0 ≤ K) (hs : ∀ y, (S y).Safe K ε) (ht : 0 ≤ t) (he : 0 < ε)
    {k : V → ℝ} (hc : ∀ y, k y = 0 ∨ k y = 1) :
    t * (Quad.statistic μ ν L x (fun y => (S y).mat) k - b*c * ν.mean k) ≤
      fixedCost b p K ε +
        variableCost b K ε t A ‖Quad.momentMatrix μ x‖ (Quad.defect μ ν L x) := by
  have hc' (y) : |k y| ≤ 1 := by rcases hc y with h|h <;> simp [h]
  have hu := (hx.lower ha hp hop hk (fun y => (hs y).size) hc' ht).trans
    (mean_joint_bound h hx hm hs ht he hc)
  have hv : ν.mean k ≤ 1 := ν.mean_le fun y => (le_abs_self _).trans (hc' y)
  have hb := h.pos
  have hw := mul_le_mul_of_nonneg_left hv (by unfold Shape.charge; positivity :
    0 ≤ b*(K^2/(2*ε) + 1 + Shape.charge K ε t A * (K^2*‖Quad.momentMatrix μ x‖)))
  unfold meanBudget at hu
  unfold fixedCost variableCost
  linarith only [hu,hw]

end Subthree.Ent.Normal
