import Subthree.SampleResidual

/-! If every bounded test of vanishing four-cycle average has zero limiting pairing with the kernel, every clipped kernel admits arbitrarily accurate finite tables. -/
noncomputable section
namespace Subthree.Frob.Tables
open Overlaps Real Filter Finset Observe Ultra Weighted Labels Labels.Samples Cells
open Frob.Residual.Retain.Chaos (clipped clipped_mem)
open scoped Topology Classical
variable {W V L : ℕ → Type} [∀ i, Fintype (W i)] [∀ i, Fintype (V i)] [∀ i, Fintype (L i)]
  {μ : ∀ i, Weights (W i)} {ν : ∀ i, Weights (V i)}
  {K : ∀ i, W i → V i → ℝ} {M a b ε : ℝ}

def detects (μ : ∀ i, Weights (W i)) (ν : ∀ i, Weights (V i))
    (K : ∀ i, W i → V i → ℝ) :=
  ∀ (T : ∀ i, W i → V i → ℝ) (M : ℝ), 0 ≤ M →
    (∀ᶠ i in U, ∀ x y, |T i x y| ≤ M) →
    Tendsto (fun i => box (μ i) (ν i) (T i)) U (𝓝 0) →
    Tendsto (fun i => bracket (μ i) (ν i) (T i) (K i)) U (𝓝 0)

theorem detects.approximate (h : detects μ ν K) (hM : 0 ≤ M) (he : 0 < ε) :
    ∃ P : Table W V M, ∀ᶠ i in U, cost μ ν K P i < ε := by
  obtain ⟨b,hb,hopt⟩ := optimal μ ν K hM
  let a (l : ℕ) := (1:ℝ)/(l+1)
  have hl : Tendsto a atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hr (l) : ∀ᶠ i in U, ∃ T, near μ ν K M b (a l) i T := by
    have ha : 0 < a l := by unfold a; positivity
    obtain ⟨P,hp⟩ := hopt _ (pow_pos ha 2)
    exact Tables.approximate hM hb ha P hp
  obtain ⟨k,hk,_,ht⟩ := Ultra.select _ hr
  obtain ⟨T,hT⟩ := Ultra.witnesses ht
  have hu := hl.comp hk
  have hx := (hu.mul_const (2+1^2)).const_mul (M^3)
  rw [zero_mul,mul_zero] at hx
  have hz := h T M hM (hT.mono fun _ hi => hi.1)
    (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hx
      (Eventually.of_forall fun _ => box_nn _ _ _) (hT.mono fun _ hi => hi.2.1))
  have hn := le_of_tendsto_of_tendsto ((hu.pow 2).const_sub b)
    (hz.add (hu.mul_const (2+M^2))) (hT.mono fun _ hi => hi.2.2)
  rw [zero_pow (by decide : 2 ≠ 0),sub_zero,zero_mul,zero_add] at hn
  obtain ⟨P,hp⟩ := hopt _ he
  exact ⟨P,(cost_tendsto μ ν K hM P).eventually
    (gt_mem_nhds (hp.trans_le (add_le_of_nonpos_left hn)))⟩

end Subthree.Frob.Tables
