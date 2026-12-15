import Subthree.RunSplitAverage

/-! Nonnegative graph errors tending to zero in mean vanish at almost every sampled point along the ultrafilter. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}

variable [∀ i, Fintype (W i)] {μ : ∀ i, Weights (W i)} {f g : ∀ i, W i → ℝ}

theorem vanishing_mean [∀ i, Nonempty (W i)] (hf : ∀ i w, 0 ≤ f i w)
    (ht : Tendsto (fun i => (μ i).mean (f i)) U (𝓝 0)) :
    Converges μ f (fun _ => 0) := by
  have hb {ε : ℝ} (he : 0 < ε) : ∀ᶠ i in U, (μ i).mean (fun w => |f i w|) ≤ ε := by
    simp only [abs_of_nonneg (hf _ _)]
    exact ht.eventually (ge_mem_nhds he)
  have hc : Converges μ f (value f) := converges_first (hb one_pos)
  have hn : 0 ≤ᵐ[law μ] value f := by
    filter_upwards [hc] with x hx
    exact ge_of_tendsto hx (Eventually.of_forall fun _ => hf _ _)
  have hz : (∫ x, value f x ∂law μ) = 0 := by
    refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (integral_nonneg_of_ae hn)
    exact (hc.budget (hb (half_pos he))).trans_eq (by ring)
  have he := (integral_eq_zero_iff_of_nonneg_ae hn (hc.integrable (hb one_pos))).mp hz
  filter_upwards [hc,he] with x hx he'
  rwa [he'] at hx

end Subthree.Frob.Loeb
