import Subthree.WindowMultiplicity

/-! The complete selection identity factors the law on every fixed population through the same empty-window event. -/
noncomputable section
namespace Subthree.Frob.Prefix
open Real Finset Filter MeasureTheory
open scoped Topology ENNReal Classical
variable {Ω Ξ : Type} [MeasurableSpace Ω] [MeasurableSpace Ξ] {P : Measure Ω}
  {r s k : ℕ}
variable {D : Paths Ω} {ω : Ω}
variable {S T : Set Space}
variable {m : ℕ} {H : (Fin k → Space) → ℝ≥0∞}
open ProbabilityTheory
variable {F : Ω → Ξ} {A : Set Ξ} {B : Set ℝ≥0∞}

def Paths.CompleteSelection (D : Paths Ω) (P : Measure Ω) (r : ℕ) (S : Set Space)
    (F : Ω → Ξ) :=
  ∀ m, ∀ A : Set Ξ, MeasurableSet A → ∀ C : Set (Fin m → Space), MeasurableSet C →
    D.joint r S m P (D.slice r S m (F ⁻¹' A) ×ˢ C) =
      P (D.slice r S 0 (F ⁻¹' A)) * D.drawOn r S m P C

def Paths.likelihood (D : Paths Ω) (P : Measure Ω) (r : ℕ) (S : Set Space)
    (H : (Fin k → Space) → ℝ≥0∞) (B : Set ℝ≥0∞) (m : ℕ) :=
  D.drawOn r S m P (allTally H ⁻¹' B) / arrangements m

lemma Paths.CompleteSelection.factor (hc : D.CompleteSelection P r S F) (hs : MeasurableSet S)
    (hf : Measurable F) (hH : Measurable H) (ha : MeasurableSet A)
    (hb : MeasurableSet B) (m : ℕ) :
    P (D.slice r S m (F ⁻¹' A) ∩ D.statistic r S H ⁻¹' B) =
      P (D.slice r S 0 (F ⁻¹' A)) * D.likelihood P r S H B m := by
  rw [likelihood,div_eq_mul_inv,← mul_assoc,← div_eq_mul_inv,
    ENNReal.eq_div_iff (arrangements_pos m) (arrangements_finite m),
    ← D.slice_mass P r hs hH m (hf ha) hb,hc m A ha _ (allTally_meas m hH hb)]

end Subthree.Frob.Prefix
