import Subthree.PointFastLimit

/-! A limit in the second norm is in L². Distances obey a triangle inequality on the measurable representatives. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
open Loeb
variable {F : ℕ → Ω → ℝ} {X : Ω → ℝ}

lemma lp_limit (hF : ∀ n, MemLp (F n) 2 P)
    (ht : Tendsto (fun n => eLpNorm (F n - X) 2 P) atTop (𝓝 0)) :
    MemLp X 2 P := by
  obtain ⟨n,hn⟩ := (ht.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < ⊤ from bot_lt_top))).exists
  have hh : MemLp (F n-X) 2 P := hn
  simpa only [sub_sub_cancel] using (hF n).sub hh

lemma norm_triangle (P : Measure Ω) (f g h : Ω → ℝ) :
    eLpNorm (f-h) 2 P ≤ eLpNorm (f-g) 2 P + eLpNorm (g-h) 2 P := by
  rw [← sub_add_sub_cancel f g h]
  exact eLpNorm_add_le (by norm_num)

theorem Fast.almost (h : Fast P F X) (hF : ∀ n, MemLp (F n) 2 P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 (X ω)) := by
  obtain ⟨t,hc⟩ := h.cauchy
  obtain ⟨ha,_⟩ := speed_limit hF t hc
  obtain ⟨u,hu,ht⟩ := (tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2:ℝ≥0∞) ≠ 0)
    h.tendsto).exists_seq_tendsto_ae
  filter_upwards [ha,ht] with ω hw hv
  rw [← tendsto_nhds_unique (hw.comp hu.tendsto_atTop) hv]
  exact hw

end Subthree.Frob.Prefix
