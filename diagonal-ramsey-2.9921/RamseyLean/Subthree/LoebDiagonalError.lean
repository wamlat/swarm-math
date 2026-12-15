import Subthree.RunTrackLimit

/-! Choose growing thresholds and approximation indices along which the integral errors become summable. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Prefix
variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}

theorem diagonal_error (G : ℕ → ℕ → Ω → ℝ) (hn : ∀ k m x, 0 ≤ G k m x)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop, ∀ᶠ m in atTop,
      Integrable (G k m) ρ ∧ (∫ x, G k m x ∂ρ) ≤ ε) :
    ∃ k m : ℕ → ℕ, Tendsto k atTop atTop ∧ Tendsto m atTop atTop ∧
      ∀ᵐ x ∂ρ, Tendsto (fun r => G (k r) (m r) x) atTop (𝓝 0) := by
  have hu r : ∃ k m, r ≤ k ∧ r ≤ m ∧
      Integrable (G k m) ρ ∧ (∫ x, G k m x ∂ρ) ≤ speed r := by
    obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop r).and (h _ (speed_pos r))).exists
    obtain ⟨m,hm,hh⟩ := ((eventually_ge_atTop r).and hk').exists
    exact ⟨k,m,hk,hm,hh⟩
  choose k m hk hm hi hb using hu
  exact ⟨k,m,tendsto_atTop_mono hk tendsto_id,tendsto_atTop_mono hm tendsto_id,
    summable_error (G := fun r => G (k r) (m r)) hi (fun _ => hn _ _)
      (show Summable speed from summable_geometric_of_lt_one (by norm_num) (by norm_num)) hb⟩

end Subthree.Frob.Loeb
