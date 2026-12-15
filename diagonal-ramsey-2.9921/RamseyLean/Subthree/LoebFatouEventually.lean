import Subthree.LoebFatouBound

/-! Only a tail of the approximating nonnegative functions needs to satisfy the integral bound. -/
noncomputable section
namespace Subthree.Frob.Loeb
open Real Filter Finset Ultra Overlaps Cells MeasureTheory
open scoped Topology ENNReal Classical
variable {W V : ℕ → Type} {A B : Type} {E F : Event W}
open Prefix
variable {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Ω}

lemma fatou_eventually {G : ℕ → Ω → ℝ} {H : Ω → ℝ} {C : ℝ} (hc : 0 ≤ C)
    (he : ∀ᵐ x ∂ρ, Tendsto (fun n => G n x) atTop (𝓝 (H x)))
    (hn : ∀ n x, 0 ≤ G n x)
    (hb : ∀ᶠ n in atTop, Integrable (G n) ρ ∧ (∫ x, G n x ∂ρ) ≤ C) :
    Integrable H ρ ∧ (∫ x, H x ∂ρ) ≤ C := by
  obtain ⟨t,ht⟩ := eventually_atTop.mp hb
  refine fatou_budget (G := fun n => G (n+t)) hc
    (he.mono fun _ hx => hx.comp (tendsto_add_atTop_nat t))
    (fun n => (ht _ (Nat.le_add_left t n)).1) ?_
  intro n
  simp only [Real.norm_eq_abs,abs_of_nonneg (hn _ _)]
  exact (ht _ (Nat.le_add_left t n)).2

end Subthree.Frob.Loeb
