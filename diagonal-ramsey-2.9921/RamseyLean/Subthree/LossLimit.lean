import Subthree.RunLossUniform

/-! The signed cost for sublists converges to zero with the graph limit taken first. -/
noncomputable section
namespace Subthree.Labels
open Overlaps Real Finset Weighted Filter Frob
open scoped Topology Classical
variable {W V I : Type} [Fintype W] [Fintype V] [Fintype I]
  {μ : Weights W} {ν : Weights V} {L : W → V → ℝ} {f g : W → I → ℝ}
  {a b : I → Finset V} {r B δ C D : ℝ} {n k m : ℕ}
variable {u v : W → I → ℝ} {K H : I → W → W → ℝ} {d : ℝ}

lemma sub_cost_limit (k m : ℕ) (b B C D : ℝ) {N : ℕ → ℕ}
    (hn : Tendsto N Ultra.U atTop) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ l in atTop, ∀ᶠ i in Ultra.U,
      4 * subCost (N i) k m b B C D (Ultra.allowance l) < ε := by
  have hl := (((small_limit k m b B).comp Ultra.allowance_limit).abs).const_mul 4
  rw [abs_zero,mul_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds he)] with l ht
  have hi := ((((sharp_limit k m b B C D (Ultra.allowance l)).comp hn).abs).add
    (((signCost_limit k m b B C D).comp hn).const_mul 2)).const_mul 4
  rw [mul_zero,add_zero] at hi
  exact hi.eventually (gt_mem_nhds ht)

lemma FactorBound.weaken {e : ℝ} (h : FactorBound μ f g K d) (he : d ≤ e) :
    FactorBound μ f g K e :=
  fun u v hu hv => (h u v hu hv).trans he

end Subthree.Labels
