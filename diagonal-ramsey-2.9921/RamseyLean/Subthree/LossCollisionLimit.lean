import Subthree.LossCollisionCost

/-! Take the graph limit at fixed spectral threshold, then increase the spectral threshold. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Filter Finset Observe Frob Ultra Weighted
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {f g : W → I → ℝ} {L : W → V → ℝ}
  {a : I → Finset V} {n k m r : ℕ} {C D B b δ η d H : ℝ}
  {G : I → I → Prop} {u : V → I → ℝ} {w : W × W}

theorem collision_cost_limit (m : ℕ) (B C D d δ : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ ∀ᶠ n in atTop, collisionCost m B C D d δ t n < ε := by
  have h := ((((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).const_div_atTop
    (massBound m D)).const_mul B).const_mul (C*D*surcharge δ)).const_mul 2
  simp only [mul_zero] at h
  obtain ⟨t,ht,hp⟩ := ((eventually_gt_atTop (0:ℝ)).and (h.eventually (gt_mem_nhds he))).exists
  have hl := (pairLevel_zero.abs.mul_const (massBound m D +
    massBound (responseWidth m t (surcharge δ) d) (responseConstant B t (surcharge δ) d))).add_const
      (2 * (C*D*surcharge δ*(B*(massBound m D/t^2))))
  rw [abs_zero,zero_mul,zero_add] at hl
  exact ⟨t,ht,hl.eventually (gt_mem_nhds hp)⟩

end Subthree.Labels
