import Subthree.PriorRegime

/-! The third moment tends to zero for every bounded row mask along a compact sequence. -/
noncomputable section
open Real Filter Finset Matrix
namespace Subthree.Frob
open scoped Matrix.Norms.Frobenius RealInnerProductSpace Topology
open Ultra

variable {I J K L : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Fintype (K i)] [∀ i, Fintype (L i)] {n : ℕ → ℕ}

namespace Residual
open Overlaps Tensor
namespace Retain
variable {W : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, DecidableEq (I i)]
  [∀ i, DecidableEq (W i)]
  {μ : ∀ i, Weights (W i)} {x : ∀ i, W i → Vec (I i)}
  {A B C D : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  [Fintype C] [DecidableEq C] [Fintype D] [DecidableEq D]
  {a b d c δ ρ ε M : ℝ}

omit [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] in
lemma mask_bound (f : Mask W) : ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in U, ∀ w, |f.f i w| ≤ M := by
  obtain ⟨M,hM⟩ := f.bound
  exact ⟨max M 1,zero_lt_one.trans_le (le_max_right _ _),
    hM.mono fun i hi w => (hi w).trans (le_max_left _ _)⟩

lemma Regime.cubic_limit (h : Regime μ x n d b a c) (f : Mask W) :
    Tendsto (fun i => ‖masked (μ i) (x i) (f.f i) * Quad.features (μ i) (x i) (x i)‖)
      U (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨M,hM,hf⟩ := mask_bound f
  have hd := h.length
  have hb := h.cost
  let ρ := (ε/2)^4/(M^2*d*(M^2*b))
  have hr : 0 < ρ := by unfold ρ; positivity
  obtain ⟨δ,hδ,ht⟩ := h.compact _ (div_pos hd hb) ρ hr
  have hl : M^2*d*(M^2*b)*ρ ≤ (ε/2)^4 := by
    rw [← le_div_iff₀' (by positivity)]
  have hu := (tendsto_natCast_atTop_atTop.comp h.grows).const_div_atTop
    (M^2*b*Weighted.momentBound a c 4/δ)
  filter_upwards [h.prior,hf,ht,hu.eventually (gt_mem_nhds (show 0 < (ε/2)^2 by positivity))]
    with i hp hi hh hs
  rw [Real.dist_eq,sub_zero,abs_norm]
  exact cube_test hp hi hM hδ hr.le he hh hl hs

end Retain

end Residual

end Subthree.Frob
