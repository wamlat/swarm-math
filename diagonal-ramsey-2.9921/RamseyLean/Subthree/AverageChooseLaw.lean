import Subthree.AverageHighMass

/-! Choose a stable pivot law supported on high columns, with an explicit pointwise density bound. -/
noncomputable section
namespace Subthree
open Overlaps Real Filter Finset Frob Observe
open scoped Topology

namespace Averaging
variable {W V : Type} [Fintype W] [Fintype V]
  {μ ρ σ θ : Weights W} {ν : Weights V} {K : V → W → ℝ}
  {M L a b c d p ε D : ℝ} {n k : ℕ} {f g : W → ℝ}

open ES
variable [DecidableEq W] [DecidableEq V] {A : Finset V} {B : Finset W}

lemma cut_dominate (h : a ≤ mass μ B) (hp : 0 < a) (w : W) :
    (cutLaw μ B).mass w ≤ a⁻¹ * μ.mass w := by
  rw [inv_mul_eq_div,le_div_iff₀ hp]
  apply (mul_le_mul_of_nonneg_left h ((cutLaw μ B).nonneg w)).trans
  rw [cut_point]
  exact mul_le_of_le_one_right (μ.nonneg _) (by split <;> norm_num)

lemma select_law (hr : Range K M) (hm : 0 < M) (he : 0 < ε) (hd : 0 ≤ D)
    (hn : M^2 < n*d^2) (h : D*(mass ν A*mass μ B) + 2*ε ≤ rect ν μ K A B) :
    ∃ ρ : Weights W, (∀ w, ρ.mass w ≤ (2^n*(ε/M)⁻¹) * μ.mass w) ∧
      Regular (cutLaw ν A) K ρ d ∧ D+ε ≤ (cutLaw ν A).mean (profile K ρ) := by
  let S := goodColumns ν K A B (D+ε)
  have ht : ε/M ≤ mass μ S := (high_mass hr hm he hd h).2
  have hp := div_pos he hm
  obtain ⟨ρ,hρ,hs⟩ := regular_law hr (cutLaw ν A) (cutLaw μ S) hn
  refine ⟨ρ,?_,hs,?_⟩
  · intro w
    rw [mul_assoc]
    exact (hρ w).trans (mul_le_mul_of_nonneg_left (cut_dominate ht hp w) (by positivity))
  unfold profile
  rw [Weights.mean_comm]
  exact cut_lower (hp.trans_le ht) (fun _ hw => (mem_filter.mp hw).2) hρ

end Averaging

end Subthree
